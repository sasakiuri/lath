//! Scope boundaries, source identities and manuscript items.

use super::{Graph, Scope};
use serde_json::{json, Value};
use std::collections::HashMap;

impl Graph<'_> {
    fn declaration_name(&self, node: usize) -> String {
        if self.kind(node) == "definition" {
            self.words(self.children(node)[1])
        } else {
            self.words(self.children(self.one(node, "statement").unwrap())[0])
        }
    }
    fn anchor(&self, i: usize, node: usize) -> String {
        if self.kind(node) == "libraryClaim" {
            return format!("decl:{}", self.text(self.children(node)[1]));
        }
        if self.kind(node) == "item" {
            let item = self.children(node)[0];
            match self.kind(item) {
                "declaration" => {
                    return format!(
                        "decl:{}",
                        self.declaration_name(*self.children(item).last().unwrap())
                    )
                }
                "display" => return format!("display:{}", self.text(self.children(item)[1])),
                _ => (),
            }
        }
        i.to_string()
    }

    // The parser stores postorder indices. Persist named, preorder locations
    // so adding a section before a proof does not rename that proof.
    pub(super) fn locations(&mut self, root: usize) -> Vec<Value> {
        let mut syntax = Vec::with_capacity(self.tree.len());
        self.origins[root] = "syntax".into();
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            let mut counts = HashMap::new();
            let mut children = Vec::new();
            for (i, &child) in self.tree[node].children.iter().enumerate() {
                let anchor = self.anchor(i, child);
                let count = counts.entry(anchor.clone()).or_insert(0);
                *count += 1;
                let mut id = format!("{}/{}", self.origin(node), anchor);
                if *count > 1 {
                    id += &format!("#{count}");
                }
                self.origins[child] = id.clone();
                children.push(id);
            }
            syntax.push(json!({"id":self.origin(node),"span":self.tree[node].span,"kind":self.kind(node),"children":children}));
            stack.extend(self.children(node).iter().rev().copied());
        }
        syntax
    }

    fn definition(&mut self, decl: &str, body: usize, scope: &mut Scope) -> String {
        let (expr, typ, expected) = if let Some(parameter) = self.one(body, "parameter") {
            let domain = self.words(self.one(parameter, "domain").unwrap());
            self.bind(
                decl,
                scope,
                self.children(parameter)[1],
                "parameter",
                Some(&domain),
                None,
            );
            let value = self.children(self.one(body, "value").unwrap());
            let result = if value.len() == 4 {
                self.words(value[1])
            } else {
                domain.clone()
            };
            (
                *value.last().unwrap(),
                format!("{domain} → {result}"),
                result,
            )
        } else {
            let domain = self.words(self.one(body, "domain").unwrap());
            if let Some(formula) = self.one(body, "formula") {
                self.bind(
                    decl,
                    scope,
                    self.children(body)[5],
                    "set_element",
                    Some(&domain),
                    None,
                );
                (formula, format!("Set {domain}"), "Prop".to_owned())
            } else {
                (self.one(body, "term").unwrap(), domain.clone(), domain)
            }
        };
        let id = self.expr(expr, scope, Some(&expected));
        self.edge(decl, "body", &id);
        typ
    }

    fn statement(&mut self, decl: &str, node: usize, scope: &mut Scope) -> String {
        for binding in self.all(node, "binding") {
            let typ = {
                let parts = self.children(binding);
                self.words(self.children(parts[parts.len() - 2])[1])
            };
            let names = std::iter::once(binding).chain(self.all(binding, "moreName"));
            for name in names {
                let id = self.bind(
                    decl,
                    scope,
                    self.children(name)[1],
                    "parameter",
                    Some(&typ),
                    None,
                );
                if self.text(self.children(binding)[0]) == "implicit" {
                    self.row_mut(&id)["implicit"] = json!(true);
                }
            }
        }
        for premise in self.all(node, "premise") {
            let prop = self.expr(self.one(premise, "formula").unwrap(), scope, Some("Prop"));
            self.bind(
                decl,
                scope,
                self.children(premise)[1],
                "premise",
                Some("Proof"),
                Some(&prop),
            );
        }
        let id = self.expr(self.one(node, "formula").unwrap(), scope, Some("Prop"));
        self.edge(decl, "conclusion", &id);
        id
    }

    fn declaration(&mut self, wrapper: usize, outer: &mut Scope) {
        let visibility = self
            .one(wrapper, "visibility")
            .map_or("public".into(), |v| self.words(v));
        let node = *self.children(wrapper).last().unwrap();
        let name = self.declaration_name(node);
        let form = if self.kind(node) == "definition" {
            "definition".into()
        } else {
            self.words(self.children(node)[0])
        };
        let valid = outer.get(&name).is_none();
        let status = if valid { "unchecked" } else { "invalid" };
        let id = self.record(
            node,
            "declaration",
            json!({"form":form,"name":name,"visibility":visibility,"status":status}),
        );
        let mut local = outer.clone();
        let typ = if let Some(body) = self.one(node, "body") {
            Some(self.definition(&id, body, &mut local))
        } else {
            let statement = self.one(node, "statement").unwrap();
            let goal = self.statement(&id, statement, &mut local);
            if form != "conjecture"
                && self.one(statement, "binding").is_none()
                && self.one(statement, "premise").is_none()
            {
                self.closed_claims.insert(id.clone(), goal.clone());
            }
            if let Some(proof) = self.one(node, "proof") {
                self.proof(proof, &mut local, &id, Some(&goal));
            }
            (form != "conjecture").then(|| "Proof".to_owned())
        };
        self.row_mut(&id)["type"] = json!(typ);
        // Delay installation until after the body, excluding self references.
        outer.insert(name.clone(), (id.clone(), typ.filter(|_| valid)));
        self.anchors.entry(name).or_default().push(id);
    }

    fn paper(&mut self, node: usize, scope: &Scope) {
        let display = self.kind(node) == "display";
        let form = if display {
            "equation".into()
        } else {
            self.words(self.children(node)[0])
        };
        let mut value = self.words(self.children(node)[1]);
        if self.kind(node) == "heading" {
            value = serde_json::from_str(&value).expect("parser validated quoted text");
        }
        let id = self.record(node, "paper", json!({"form":form,"value":value}));
        if display {
            self.anchors.entry(value).or_default().push(id.clone());
            let expr = self.expr(self.one(node, "formula").unwrap(), scope, Some("Prop"));
            self.edge(&id, "formula", &expr);
        } else if form == "reference" {
            self.links.push((id, value));
        }
    }

    pub(super) fn document(&mut self, root: usize, mut scope: Scope) {
        for child in self.children(root).to_vec() {
            if self.kind(child) == "item" {
                let item = self.children(child)[0];
                if self.kind(item) == "declaration" {
                    self.declaration(item, &mut scope);
                } else {
                    self.paper(item, &scope);
                }
            } else {
                let form = self.text(self.children(child)[0]).to_owned();
                let name = self.words(self.children(child)[1]);
                let key = self.record(child, "module", json!({"form":form,"name":name}));
                if form == "export" {
                    self.links.push((key, name));
                }
            }
        }
        for (key, name) in std::mem::take(&mut self.links) {
            let status = match self.anchors.get(&name).map(Vec::as_slice) {
                Some([id]) => {
                    let target = id.clone();
                    self.edge(&key, "target", &target);
                    "bound"
                }
                Some(_) => "ambiguous",
                None => "unknown",
            };
            self.row_mut(&key)["status"] = json!(status);
        }
    }
}
