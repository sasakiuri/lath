//! Explain the selected order proof, including the local evidence underneath
//! derived premises. Never rerun search or select facts by their spelling.
use super::select::{render, Names};
use crate::derive;
use serde_json::{json, Value};

fn sources(links: &[Value], first: usize, names: &Names<'_>) -> Option<Vec<Value>> {
    let mut pending = vec![first];
    let mut out = vec![];
    while let Some(i) = pending.pop() {
        let row = links.get(i)?;
        if let Some(id) = row["source"].as_str() {
            out.push(json!({"id":id,"name":names.get(id),
                "statement":render(&row["goal"], names, false)?, "link":i}));
        }
        for child in row["inputs"].as_array()?.iter().rev() {
            let index = usize::try_from(child.as_u64()?).ok()?;
            if index >= i {
                return None;
            }
            pending.push(index);
        }
    }
    Some(out)
}

fn sign(goal: &Value, reversed: bool, names: &Names<'_>) -> Option<Value> {
    let (zero, factor) = if reversed { (3, 2) } else { (2, 3) };
    if goal[zero] != json!(["number", goal[factor][1], "0"]) {
        return None;
    }
    let label = match (reversed, goal[0].as_str()?) {
        (true, "<") => "negative",
        (true, "≤") => "nonpositive",
        (false, "<") => "positive",
        (false, "≤") => "nonnegative",
        _ => return None,
    };
    Some(json!({"text":render(&goal[factor], names, false)?, "operand":goal[factor], "sign":label}))
}

pub(super) fn describe(trace: &Value, names: &Names<'_>) -> Option<Value> {
    let goal = &trace["reduced"];
    let relation = goal[0].as_str().filter(|op| matches!(*op, "<" | "≤"))?;
    let root = trace["root"]
        .as_u64()
        .and_then(|i| trace["links"].get(i as usize));
    let rule = root.and_then(|r| r["rule"].as_str());
    let method = match rule {
        Some(name) => derive::phrase(name)?,
        None => trace["name"].as_str()?,
    };
    let (operation, direction, comparisons) = match method {
        "multiplication by a positive quantity" | "multiplication by a nonnegative quantity" => {
            ("scale", "preserved", 1)
        }
        "multiplication by a negative quantity" | "multiplication by a nonpositive quantity" => {
            ("scale", "reversed", 1)
        }
        "multiplication of inequalities" => ("product", "combined", 2),
        "monotonicity of addition" | "strict monotonicity of addition" => ("sum", "combined", 2),
        "positivity of a product" | "nonnegativity of a product" => ("product", "combined", 0),
        _ => return None,
    };
    let mut details = json!({"operation":operation,"relation":relation,"verified":false});
    let Some(root) = root else {
        // Only report an actual failed side condition. In particular, a
        // failed attempt is never a certificate for the opposite sign.
        let missing = trace.get("blockedOn")?.as_array()?;
        let text = render(&trace["blockedOn"], names, false)?;
        details["missing"] = json!({"goal":missing,"statement":text});
        let mut lines = vec![format!("Still needed for this step  {text}")];
        if operation == "scale"
            && relation == "<"
            && trace["blockedOn"][2] == json!(["number", goal[2][1], "0"])
            && trace["blockedOn"][3] == trace["blockedOn"][2]
            && [2_usize, 3]
                .into_iter()
                .any(|i| goal[2][i] == trace["blockedOn"][2] && goal[3][i] == goal[2][i])
        {
            lines.push("Multiplication by zero makes both products equal.".to_owned());
        }
        details["lines"] = json!(lines);
        return Some(details);
    };

    let links = trace["links"].as_array()?;
    let mut conditions = vec![];
    let mut factors = vec![];
    let mut lines = vec![];
    for (index, input) in root["inputs"].as_array()?.iter().enumerate() {
        let at = usize::try_from(input.as_u64()?).ok()?;
        let row = links.get(at)?;
        let text = render(&row["goal"], names, false)?;
        let evidence = sources(links, at, names)?;
        let mut names_used = vec![];
        for leaf in &evidence {
            let name = leaf["name"].as_str().unwrap_or("earlier step");
            let statement = leaf["statement"].as_str()?;
            names_used.push(if statement == text {
                name.to_owned()
            } else {
                format!("{name} ({statement})")
            });
        }
        let reason = if names_used.is_empty() {
            format!(
                "by {}",
                derive::phrase(row["rule"].as_str()?).unwrap_or("derivation")
            )
        } else {
            format!("from {}", names_used.join(", "))
        };
        let role = if index < comparisons {
            "Comparison"
        } else {
            let mut value = sign(&row["goal"], direction == "reversed", names)?;
            value["condition"] = json!(index);
            factors.push(value);
            "Sign"
        };
        lines.push(format!("{role}  {text}  {reason}"));
        conditions.push(json!({"goal":row["goal"],"statement":text,
            "rule":row["rule"],"role":role.to_lowercase(),"sources":evidence,"link":at}));
    }
    if operation == "scale" {
        let side = if rule?.ends_with("_left") {
            "left"
        } else {
            "right"
        };
        let factor = factors.first()?;
        let what = factor["text"].as_str()?;
        let label = factor["sign"].as_str()?;
        lines.insert(
            0,
            format!("The {label} factor {what} is on the {side}. The direction of {relation} is {direction}."),
        );
        if conditions.first()?["rule"] == "le_of_lt" {
            lines.push("This rule allows a zero factor, so it proves only ≤.".to_owned());
        }
        details["side"] = json!(side);
    } else if operation == "product" && comparisons == 2 {
        // The second strict-product law compares the right operands
        // first. The other laws compare the left operands first.
        let (a, b) = if rule? == "mul_lt_mul_of_pos_of_nonneg" {
            (2, 3)
        } else {
            (3, 2)
        };
        let middle = json!(["*", goal[2][1], goal[a][2], goal[b][3]]);
        let first = conditions[if a == 2 { 1 } else { 0 }]["goal"][0].as_str()?;
        let second = conditions[if a == 2 { 0 } else { 1 }]["goal"][0].as_str()?;
        let chain = format!(
            "{} {first} {} {second} {}",
            render(&goal[2], names, false)?,
            render(&middle, names, false)?,
            render(&goal[3], names, false)?
        );
        lines.insert(0, chain.clone());
        details["chain"] = json!(chain);
    }
    details["direction"] = json!(direction);
    details["conditions"] = Value::Array(conditions);
    details["factors"] = Value::Array(factors);
    details["lines"] = json!(lines);
    details["rule"] = json!(rule);
    Some(details)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{completion, service::select::select};

    const ORDERS: &str = include_str!("../../../../docs/milestones/SignedOrder.lath");

    fn example(name: &str) -> String {
        let start = ORDERS.find(&format!("theorem {name}\n")).unwrap();
        ORDERS[start..].split_once("\nend\n").unwrap().0.to_owned() + "\nend\n"
    }

    fn inspect(source: &str) -> Value {
        let name = source.split_whitespace().nth(1).unwrap();
        let report = completion::inspect(source, "Orders", 512);
        select(source, "Orders", &report, name, "s1", false, 512).unwrap()
    }

    #[test]
    fn reverse_both_sides_only_for_the_same_negative_factor() {
        for (name, side) in [("leftNegative", "left"), ("rightNegative", "right")] {
            let source = example(name);
            let shown = inspect(&source);
            let order = &shown["inequality"];
            assert_eq!(order["side"], side);
            assert_eq!(order["direction"], "reversed");
            assert_eq!(order["conditions"][0]["statement"], "x < y");
            assert_eq!(order["conditions"][1]["sources"][0]["name"], "hc");
            assert_eq!(order["factors"][0]["sign"], "negative");
            assert_eq!(order["factors"][0]["text"], "c");
            assert_eq!(order["verified"], false);
            for changed in ["x < 0", "0 < c", "c ≤ 0"] {
                let view = inspect(&source.replace("c < 0", changed));
                assert_eq!(view["inequality"]["missing"]["statement"], "c < 0");
                assert!(view["completion"]["term"].is_null());
            }
            let changed = source.replace("x < y", "y < x");
            assert_eq!(inspect(&changed)["completion"]["status"], "unresolved");
        }
        let source = example("leftNegative").replace("c * x", "y * x");
        assert_eq!(inspect(&source)["completion"]["status"], "unresolved");
    }

    #[test]
    fn zero_loses_strictness_and_keeps_the_original_comparison() {
        let source = example("possiblyZero");
        let weak = inspect(&source);
        let bound = &weak["inequality"]["conditions"][0];
        assert_eq!(bound["rule"], "le_of_lt");
        assert_eq!(bound["statement"], "x ≤ y");
        assert_eq!(bound["sources"][0]["statement"], "x < y");
        assert_eq!(bound["sources"][0]["name"], "h");
        assert_eq!(weak["inequality"]["factors"][0]["sign"], "nonnegative");
        let zero = example("atZero");
        let shown = inspect(&zero);
        assert_eq!(shown["inequality"]["conditions"][1]["rule"], "le_refl");
        let strict = zero.replace("≤", "<").replace("nonnegative", "positive");
        let failed = inspect(&strict);
        assert_eq!(failed["inequality"]["missing"]["statement"], "0 < 0");
        assert!(failed["inequality"]["lines"][1]
            .as_str()
            .unwrap()
            .contains("equal"));
        assert_eq!(failed["completion"]["status"], "unresolved");
    }

    #[test]
    fn product_uses_the_intermediate_product_justified_by_both_signs() {
        for (name, chain, required) in [
            ("productWeak", "a * c ≤ b * c ≤ b * d", "0 ≤ b"),
            ("productStrictFirst", "a * c < b * c ≤ b * d", "0 ≤ b"),
            ("productStrictSecond", "a * c < a * d ≤ b * d", "0 ≤ d"),
        ] {
            let source = example(name);
            let shown = inspect(&source);
            let order = &shown["inequality"];
            assert_eq!(order["chain"], chain);
            assert_eq!(order["conditions"].as_array().unwrap().len(), 4);
            assert_eq!(order["conditions"][3]["statement"], required);
            assert_eq!(order["factors"][1]["condition"], 3);
            let changed = source.replace(required, "0 ≤ 0");
            let failed = inspect(&changed);
            assert_eq!(failed["inequality"]["missing"]["statement"], required);
            assert!(failed["inequality"].get("chain").is_none());
        }
    }
}
