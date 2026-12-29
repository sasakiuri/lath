//! Every consumed token has a corresponding trusted spelling. The only
//! nonliteral outputs are bounded decimal digits and validated ASCII names.

use super::{scan, Checked, Document, Failure, Span, Token};
use serde_json::{json, Value};
use std::collections::BTreeSet;

// ASCII identifier spellings from the pinned environment. Regenerate
// after a pin change with import Mathlib.Data.Real.Basic and
// run_meta do IO.println (Lean.toJson (Lean.Parser.getTokenTable (← Lean.getEnv)).values).compress
// then keep [A-Za-z][A-Za-z0-9_]* in sorted order.
const KEYWORDS: &str =
    "PiType Prop Sort StateRefT Type abbrev add_aesop_rules add_decl_doc alias assert_exists
    assert_not_exists assert_not_imported assumeInstancesCommuteDummy at attribute axiom
    bif binder_predicate break builtin_dsimproc builtin_dsimproc_decl
    builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl by
    by_elab calc catch class continue count_heartbeats dbg_trace declare_aesop_rule_sets
    declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab
    declare_config_elab declare_int_theorems declare_simp_like_tactic declare_sint_simprocs
    declare_syntax_cat declare_uint_simprocs declare_uint_theorems decreasing_by def
    deprecate deprecated_module deriving do dsimproc dsimproc_decl elab elab_rules
    elab_stx_quot else end erase_aesop_rules eval_prec eval_prio example exists export
    extend_docs extends finally for forall from fun generalizing grind_pattern
    grind_propagator guard_min_heartbeats have haveI hiding if import in include
    include_str inductive infix infixl infixr init_grind_norm init_quot initialize
    initialize_simps_projections instance irreducible_def kerodon leading_parser lemma let
    letI let_delayed let_expr let_fun let_impl_detail let_tmp library_note local macro
    macro_rules match match_expr matches max_prec mk_iff_of_inductive_prop mod_cast mut
    mutual namespace nat_lit no_index nofun nomatch noncomputable nonrec norm_cast_add_elim
    notation notation3 omit on_failure opaque open partial partial_fixpoint postfix prefix
    private proof_wanted protected recommended_spelling register_builtin_option
    register_hint register_label_attr register_option register_parser_alias
    register_simp_attr register_tactic_tag renaming repeat return run_cmd run_elab run_meta
    says scoped seal section set_option set_premise_selector show show_panel_widgets
    show_term show_term_elab simproc simproc_decl sorry stacks structure sudo suffices
    syntax tactic_alt tactic_extension tactic_tag termination_by test_extern then theorem
    throwError throwErrorAt to trailing_parser try unif_hint universe unless unsafe unseal
    unset_option until using variable variables whatsnew where while with
    with_annotate_term with_weak_namespace without_expected_type";
const IMPORT: &str = "Mathlib.Data.Real.Basic";
const PROOFS: &str = "le_abs_self abs_le_of_sq_le_sq rfl Eq.refl Eq.symm Eq.trans congr congrArg congrFun Add.add Mul.mul
    sub_eq_add_neg neg_add neg_neg neg_zero neg_mul mul_neg Neg.neg one_add_one_eq_two Nat.cast_succ
    add_neg_cancel neg_add_cancel add_neg_cancel_left neg_add_cancel_left
    le_refl lt_trans le_trans lt_of_le_of_lt lt_of_lt_of_le le_of_lt le_of_eq le_antisymm
    add_comm mul_comm add_assoc mul_assoc add_left_comm add_right_comm mul_left_comm
    mul_right_comm two_mul mul_two pow_two mul_add add_mul add_zero zero_add mul_one one_mul
    mul_zero zero_mul zero_lt_one zero_le_one lt_add_one lt_add_of_pos_right lt_add_of_pos_left
    le_add_of_nonneg_right le_add_of_nonneg_left add_le_add add_lt_add add_lt_add_of_le_of_lt
    add_lt_add_of_lt_of_le mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right
    mul_le_mul_of_nonpos_left mul_le_mul_of_nonpos_right mul_lt_mul_of_neg_left mul_lt_mul_of_neg_right
    mul_le_mul mul_lt_mul mul_lt_mul_of_pos_of_nonneg
    mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right add_pos add_nonneg mul_pos mul_nonneg
    sq_nonneg mul_self_nonneg Nat.zero_le Nat.succ_le_succ Nat.cast_lt.mpr Nat.cast_le.mpr
    Nat.cast_lt.mp Nat.cast_le.mp Nat.cast_inj.mpr Nat.cast_inj.mp Nat.lt_succ_self
    True.intro False.elim And.intro And.left And.right Or.inl Or.inr Or.elim
    Iff.intro Iff.mp Iff.mpr Exists.intro Exists.elim Set.Subset.refl Set.Subset.trans
    Set.mem_union_left Set.mem_union_right Set.mem_inter Classical.byContradiction";
// These cannot be rebound by a header or proof. In particular an unquoted
// reserved word cannot acquire new meaning by being quoted on output.
const RESERVED: &str = "by def noncomputable theorem lemma import unsafe partial private protected
    open namespace section end export universe variable variables instance structure inductive
    axiom axioms opaque example abbrev syntax macro macro_rules elab run_elab run_tac
    initialize builtin_initialize attribute set_option include omit deriving where with
    let fun do if then else match return sorry sorryAx admit native_decide decide dbg_trace
    have show from exact intro refine induction rcases calc try repeat simp simp_all rw apply
    constructor assumption trivial eval in at as forall exists Type Prop Sort Set Nat Int Rat Real True False theory";
const RELATIONS: &str = "= ≤ < ⊆ ↔";
const ATOMS: &str = "True False ⊥ Max.max max";

fn listed(word: &str, table: &'static str) -> Option<&'static str> {
    table
        .split_ascii_whitespace()
        .find(|&allowed| allowed == word)
}

struct Reader<'a> {
    source: &'a str,
    tokens: Vec<Token<'a>>,
    at: usize,
    end: usize,
    code: String,
    mapping: Vec<[Span; 2]>,
    scope: BTreeSet<&'a str>,
    binders: Vec<&'a str>,
    provenance: Vec<Value>,
}

impl<'a> Reader<'a> {
    fn word(&self) -> &'a str {
        if self.at < self.end {
            self.tokens[self.at].word
        } else {
            ""
        }
    }

    fn error(&self, message: &'static str) -> Failure {
        if self.at < self.end {
            Failure {
                span: self.tokens[self.at].span,
                message,
            }
        } else {
            let at = self.at.checked_sub(1).map_or(0, |i| self.tokens[i].span[1]);
            Failure::at(at, message)
        }
    }

    fn range(&self, start: usize) -> Span {
        [self.tokens[start].span[0], self.tokens[self.at - 1].span[1]]
    }

    fn fragment(&self, span: Span) -> &'a str {
        &self.source[span[0]..span[1]]
    }

    fn record(&mut self, kind: &'static str, start: usize) {
        let span = self.range(start);
        self.provenance
            .push(json!({"kind":kind,"span":span,"source":self.fragment(span)}));
    }

    // Materialize gaps from spaces and original line breaks only. Replacing
    // each comment byte with a space keeps all UTF-8 offsets identical.
    fn gap(&mut self, next: usize) {
        self.code.extend(
            self.source.as_bytes()[self.code.len()..next]
                .iter()
                .map(|b| match b {
                    b'\r' => '\r',
                    b'\n' => '\n',
                    _ => ' ',
                }),
        );
    }

    fn emit(&mut self, spelling: &str) {
        let t = self.tokens[self.at];
        self.gap(t.span[0]);
        debug_assert_eq!(t.word, spelling);
        let pos = self.code.len();
        self.code.push_str(spelling);
        self.mapping.push([t.span, [pos, self.code.len()]]);
        self.at += 1;
    }

    fn eat(&mut self, s: &'static str) -> bool {
        if self.word() == s {
            self.emit(s);
            true
        } else {
            false
        }
    }

    fn expect(&mut self, s: &'static str) -> Checked<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(self.error("Unexpected or missing Lean token"))
        }
    }

    fn consume(&mut self, table: &'static str) -> Option<&'static str> {
        let literal = listed(self.word(), table)?;
        self.emit(literal);
        Some(literal)
    }

    fn identifier(&self) -> Checked<&'a str> {
        let raw = self.word();
        let name = raw
            .strip_prefix('«')
            .and_then(|s| s.strip_suffix('»'))
            .unwrap_or(raw);
        if !name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
            || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || name.len() > 128
            || (raw == name && listed(name, KEYWORDS).is_some())
            || listed(name, RESERVED).is_some()
            || listed(name, PROOFS).is_some()
        {
            return Err(self.error("Expected an inert ASCII identifier"));
        }
        Ok(name)
    }

    fn emit_identifier(&mut self, name: &str) {
        if self.word().starts_with('«') {
            self.emit(&format!("«{name}»"));
        } else {
            self.emit(name);
        }
    }

    fn fresh(&mut self) -> Checked<&'a str> {
        let name = self.identifier()?;
        if self.scope.contains(name) {
            return Err(self.error("Duplicate or shadowing name"));
        }
        self.emit_identifier(name);
        Ok(name)
    }

    // A path is legal only as a declaration or a reference to an earlier
    // local declaration. Never extend the set of imported constants here.
    fn path(&self) -> Checked<&'a str> {
        let name = self.word();
        if !name.contains('.') {
            return self.identifier();
        }
        if listed(name, PROOFS).is_some()
            || !name.split('.').all(|component| {
                component.len() <= 128
                    && crate::parser::is_name(component)
                    && listed(component, KEYWORDS).is_none()
                    && listed(component, RESERVED).is_none()
            })
        {
            return Err(self.error("Invalid qualified declaration"));
        }
        Ok(name)
    }

    fn reference(&mut self) -> Checked<()> {
        let name = self.path()?;
        if !self.scope.contains(name) {
            return Err(self.error("Unknown name or unsupported application"));
        }
        self.emit_identifier(name);
        Ok(())
    }

    fn bind(&mut self, name: &'a str) {
        self.scope.insert(name);
        self.binders.push(name);
    }

    fn pop(&mut self, size: usize) {
        for id in self.binders.drain(size..) {
            self.scope.remove(id);
        }
    }

    fn line_end(&self) -> usize {
        if self.at == self.end {
            return self.end;
        }
        let line = self.tokens[self.at].line;
        self.at + self.tokens[self.at..self.end].partition_point(|t| t.line == line)
    }

    fn indent(&self, n: usize) -> bool {
        self.at < self.end && self.tokens[self.at].indent == n
    }

    fn done(&self) -> Checked<()> {
        if self.at == self.end {
            Ok(())
        } else {
            Err(self.error("Trailing or unsupported Lean input"))
        }
    }

    fn scalar(&mut self) -> Checked<()> {
        self.consume("ℕ ℤ ℚ ℝ Nat Int Rat Real")
            .ok_or_else(|| self.error("Expected ℕ, ℤ, ℚ or ℝ"))?;
        Ok(())
    }

    fn signature(&mut self) -> Checked<()> {
        if self.eat("Prop") {
            return Ok(());
        }
        if self.eat("Set") {
            return self.scalar();
        }
        self.scalar()?;
        if self.eat("→") && !self.eat("Prop") {
            self.scalar()?;
        }
        Ok(())
    }

    fn group(&mut self, scalar_only: bool, depth: usize) -> Checked<()> {
        let mut names = vec![];
        while self.word() != ":" {
            let name = self.fresh()?;
            if names.len() >= 256 || names.contains(&name) {
                return Err(self.error("Duplicate binder or too many grouped names"));
            }
            names.push(name);
        }
        if names.is_empty() {
            return Err(self.error("Missing binder"));
        }
        self.expect(":")?;
        if scalar_only {
            self.scalar()?;
        } else if listed(self.word(), "ℕ ℤ ℚ ℝ Nat Int Rat Real Prop Set").is_some() {
            self.signature()?;
        } else {
            self.expr(false, depth + 1, false)?;
        }
        // Names in this group are outside the scope of their own domain.
        for name in names {
            self.bind(name);
        }
        Ok(())
    }

    // Validate expression shape and lexical scope without changing operator
    // order, parentheses or argument order. Lean determines precedence, types
    // and the exact implicit arguments in a fresh environment.
    fn expr(&mut self, proof: bool, depth: usize, left: bool) -> Checked<()> {
        if proof && depth == 0 {
            let words = self.tokens[self.at..self.end].iter().map(|t| t.word);
            if let Some(phrase) = crate::mir::rational::reading(words) {
                for token in crate::mir::rational::certificate(phrase).unwrap() {
                    self.expect(token)?;
                }
                return Ok(());
            }
            if self.word() == "div_self" && self.at + 2 == self.end {
                self.expect("div_self")?;
                if !self.binders.contains(&self.identifier()?) {
                    return Err(self.error("Expected a local nonzero premise"));
                }
                return self.reference();
            }
        }
        if depth >= 48 {
            return Err(self.error("Expression nesting limit"));
        }
        let mut operand = false;
        let mut count = 0;
        loop {
            if left && listed(self.word(), RELATIONS).is_some() {
                break;
            }
            if matches!(self.word(), "" | ":=" | ":" | ")" | "," | "}" | "⟩")
                || (operand && self.word() == "|")
            {
                break;
            }
            count += 1;
            if count > 256 {
                return Err(self.error("Expression length limit"));
            }
            if operand && self.consume("+ - * / = ≠ < ≤ ∈ ⊆ ∪ ∩ ∧ ∨ → ↔ ∘").is_some()
            {
                operand = false;
                continue;
            }
            if operand && self.eat("^") {
                if self.eat("(") {
                    self.expect("2")?;
                    self.expect(":")?;
                    self.consume("ℕ Nat")
                        .ok_or_else(|| self.error("Expected a natural exponent"))?;
                    self.expect(")")?;
                } else {
                    self.expect("2")?;
                }
                continue;
            }
            let checkpoint = self.binders.len();
            if self.eat("|") {
                self.expr(false, depth + 1, false)?;
                self.expect("|")?;
            } else if self.eat("(") {
                if self.eat("↑") {
                    self.expr(false, depth + 1, false)?;
                    self.expect(":")?;
                    self.consume("ℤ ℚ ℝ Int Rat Real")
                        .ok_or_else(|| self.error("Expected an explicit cast to ℤ, ℚ or ℝ"))?;
                } else {
                    self.expr(proof, depth + 1, false)?;
                    if self.eat(":") {
                        self.signature()?;
                    }
                }
                self.expect(")")?;
            } else if self.eat("∀") || self.eat("∃") {
                if self.word() == "(" {
                    while self.eat("(") {
                        self.group(true, depth)?;
                        self.expect(")")?;
                    }
                } else {
                    self.group(true, depth)?;
                }
                self.expect(",")?;
                self.expr(false, depth + 1, false)?;
            } else if self.eat("{") {
                let name = self.fresh()?;
                self.bind(name);
                self.expect("|")?;
                self.expr(false, depth + 1, false)?;
                self.expect("}")?;
            } else if proof && self.eat("⟨") {
                self.expr(true, depth + 1, false)?;
                self.expect(",")?;
                self.expr(true, depth + 1, false)?;
                self.expect("⟩")?;
            } else if self.eat("¬") || (!operand && self.eat("-")) {
                operand = false;
                continue;
            } else if self
                .word()
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_digit)
            {
                let digits = self.word();
                self.emit(digits);
            } else if self.consume(ATOMS).is_none()
                && !(proof && self.consume(PROOFS).is_some())
                && !(proof
                    && operand
                    && matches!(
                        self.tokens[self.at - 1].word,
                        "Nat.zero_le" | "le_refl" | "le_abs_self"
                    )
                    && self.eat("_"))
            {
                self.reference()?;
            }
            self.pop(checkpoint);
            operand = true;
        }
        if operand {
            Ok(())
        } else {
            Err(self.error("Expected a complete term"))
        }
    }

    fn directed(&self) -> bool {
        let remaining = &self.tokens[self.at..self.end];
        matches!(remaining, [a, b, c, ..] if a.word == "by" && b.word == "rw" && c.word == "(")
    }

    // A single named local equality with one positive occurrence.
    // No location clause, open configuration, term or tactic list.
    fn replacement(&mut self) -> Checked<()> {
        for token in ["by", "rw", "(", "occs", ":=", ".pos", "["] {
            self.expect(token)?;
        }
        let digits = self.word();
        if crate::mir::replacement::ordinal(digits).is_none() {
            return Err(self.error("Expected a positive occurrence"));
        }
        self.emit(digits);
        for token in ["]", ")", "["] {
            self.expect(token)?;
        }
        self.eat("←");
        if !self.binders.contains(&self.identifier()?) {
            return Err(self.error("Expected a local equality"));
        }
        self.reference()?;
        self.expect("]")?;
        self.done()
    }

    // Recognize the complete, fixed argument skeleton of a real rule. In
    // particular, `rw` can consume one in-scope equality and nothing else.
    fn evidence(&mut self) -> Checked<()> {
        if self.directed() {
            return self.replacement();
        }
        let tokens = &self.tokens[self.at..self.end];
        for (_, pattern) in crate::mir::scalar::RULES {
            if tokens.len() == pattern.len()
                && tokens
                    .iter()
                    .zip(*pattern)
                    .all(|(t, s)| *s == "$" || t.word == *s)
            {
                for word in *pattern {
                    if *word == "$" {
                        if matches!(pattern[0], "by" | "div_self" | "div_mul_cancel₀")
                            && !self.binders.contains(&self.identifier()?)
                        {
                            return Err(self.error("Expected a local premise"));
                        }
                        self.reference()?;
                    } else {
                        self.expect(word)?;
                    }
                }
                return Ok(());
            }
        }
        if self.eat("by") && !self.eat("exact") {
            self.expect("rfl")
        } else {
            self.expr(true, 0, false)
        }
    }

    fn link(&mut self, first: bool) -> Checked<()> {
        let start = self.at;
        let end = self.end;
        self.end = self.line_end();
        if first || !self.eat("_") {
            self.expr(false, 0, true)?;
        }
        self.consume(RELATIONS)
            .ok_or_else(|| self.error("Expected a calculation relation"))?;
        self.expr(false, 0, false)?;
        self.expect(":=")?;
        self.evidence()?;
        self.done()?;
        self.end = end;
        self.record("link", start);
        Ok(())
    }

    fn finish(&mut self, indent: usize) -> Checked<()> {
        let start = self.at;
        let end = self.end;
        self.end = self.line_end();
        let kind = self
            .consume("exact rfl calc")
            .ok_or_else(|| self.error("Unsupported proof step"))?;
        if kind == "exact" {
            if self.directed() {
                self.replacement()?;
            } else {
                if self.word() == "by" {
                    return Err(self.error("Expected a proof term after exact"));
                }
                self.evidence()?;
            }
        }
        self.done()?;
        self.end = end;
        self.record(kind, start);
        if kind == "calc" {
            let mut first = true;
            while self.indent(indent + 2) {
                self.link(first)?;
                first = false;
            }
            if first {
                return Err(self.error("Expected a calculation step"));
            }
        }
        Ok(())
    }

    fn branches(&mut self) -> Checked<()> {
        let start = self.at;
        let end = self.end;
        self.end = self.line_end();
        let scope = self.binders.len();
        if self.eat("apply") {
            self.expect("Or.elim")?;
            self.reference()?;
            self.done()?;
            self.end = end;
            self.record("disjunction", start);
            for _ in 0..2 {
                if !self.indent(2) {
                    return Err(self.error("Expected a disjunction branch"));
                }
                let marker = self.at;
                self.end = self.line_end();
                self.expect("·")?;
                self.expect("intro")?;
                let name = self.fresh()?;
                self.done()?;
                self.end = end;
                self.record("case", marker);
                self.bind(name);
                self.facts(4)?;
                self.finish(4)?;
                self.pop(scope);
            }
        } else if self.eat("rcases") {
            self.expect("lt_or_eq_of_le")?;
            self.reference()?;
            self.expect("with")?;
            let first = self.fresh()?;
            self.expect("|")?;
            let second = self.fresh()?;
            self.done()?;
            self.end = end;
            self.record("rcases", start);
            for name in [first, second] {
                if !self.indent(2) {
                    return Err(self.error("Expected a case at indentation 2"));
                }
                let marker = self.at;
                self.expect("·")?;
                self.record("case", marker);
                self.bind(name);
                self.finish(4)?;
                self.pop(scope);
            }
        } else {
            self.expect("induction")?;
            let target = self.identifier()?;
            if !self.binders.contains(&target) {
                return Err(self.error("Induction requires a local variable"));
            }
            self.reference()?;
            self.scope.remove(target);
            self.expect("with")?;
            self.done()?;
            self.end = end;
            self.record("induction", start);
            for label in ["zero", "succ"] {
                if !self.indent(2) {
                    return Err(self.error("Expected induction branch"));
                }
                let marker = self.at;
                self.end = self.line_end();
                self.expect("|")?;
                self.expect(label)?;
                if label == "succ" {
                    for _ in 0..2 {
                        let id = self.fresh()?;
                        self.bind(id);
                    }
                }
                self.expect("=>")?;
                self.done()?;
                self.end = end;
                self.record("case", marker);
                if !self.indent(4) {
                    return Err(self.error("Expected induction proof"));
                }
                self.finish(4)?;
                self.pop(scope);
            }
        }
        Ok(())
    }

    // A local fact enters the scope only after its own evidence. A nested
    // calculation has a single, unambiguous end at its last indented link.
    fn facts(&mut self, indent: usize) -> Checked<()> {
        let end = self.end;
        while self.indent(indent) && self.word() == "have" {
            let start = self.at;
            self.end = self.line_end();
            self.expect("have")?;
            let name = self.fresh()?;
            self.expect(":")?;
            self.expr(false, 0, false)?;
            self.expect(":=")?;
            if self.word() == "by" && self.at + 1 == self.end {
                self.expect("by")?;
                self.end = end;
                self.record("subproof", start);
                if !self.indent(indent + 2) || self.word() != "calc" {
                    return Err(self.error("Expected a nested calculation"));
                }
                self.finish(indent + 2)?;
            } else {
                self.evidence()?;
                self.done()?;
                self.end = end;
                self.record("have", start);
            }
            self.bind(name);
        }
        if !self.indent(indent) {
            return Err(self.error("Missing proof conclusion"));
        }
        Ok(())
    }

    fn proof(&mut self) -> Checked<()> {
        let first = self.at;
        if self.directed() {
            self.replacement()?;
            self.record("direct", first);
            return Ok(());
        }
        if !self.eat("by") {
            self.evidence()?;
            self.record("direct", first);
            return Ok(());
        }
        if self.at < self.end && self.tokens[self.at].line == self.tokens[first].line {
            if !matches!(self.word(), "exact" | "rfl") {
                return Err(self.error("Expected an inline exact or rfl proof"));
            }
            return self.finish(2);
        }
        let end = self.end;
        while self.indent(2) && matches!(self.word(), "intro" | "refine") {
            let start = self.at;
            self.end = self.line_end();
            let kind = if self.eat("intro") {
                loop {
                    let id = self.fresh()?;
                    self.bind(id);
                    if self.at == self.end {
                        break;
                    }
                }
                "intro"
            } else {
                self.expect("refine")?;
                self.expect("⟨")?;
                self.expr(false, 0, false)?;
                self.expect(",")?;
                self.expect("?_")?;
                self.expect("⟩")?;
                "refine"
            };
            self.done()?;
            self.end = end;
            self.record(kind, start);
        }
        if !self.indent(2) {
            return Err(self.error("Expected proof at indentation 2"));
        }
        self.facts(2)?;
        match self.word() {
            "apply" | "rcases" | "induction" => self.branches(),
            _ => self.finish(2),
        }
    }

    fn declaration(&mut self) -> Checked<Value> {
        let start = self.at;
        let kind = if self.eat("noncomputable") {
            self.expect("def")?;
            "def"
        } else {
            self.consume("def theorem lemma")
                .ok_or_else(|| self.error("Unsupported declaration kind"))?
        };
        let name = if kind != "def" && self.word().contains('.') {
            let path = self.path()?;
            if self.scope.contains(path) {
                return Err(self.error("Duplicate declaration"));
            }
            self.emit(path);
            path
        } else {
            self.fresh()?
        };
        while self.word() == "(" || (kind != "def" && self.word() == "{") {
            let implicit = self.eat("{");
            if !implicit {
                self.expect("(")?;
            }
            self.group(kind == "def" || implicit, 0)?;
            if kind == "def" && self.binders.len() > 1 {
                return Err(self.error("Definitions take at most one scalar input"));
            }
            self.expect(if implicit { "}" } else { ")" })?;
        }
        self.expect(":")?;
        let t = self.at;
        if kind == "def" {
            if self.binders.is_empty() {
                self.signature()?;
            } else if !self.eat("Prop") {
                self.scalar()?;
            }
        } else {
            self.expr(false, 0, false)?;
        }
        let type_span = self.range(t);
        self.expect(":=")?;
        let b = self.at;
        if kind == "def" {
            self.expr(false, 0, false)?;
            self.record("definition", b);
        } else {
            self.proof()?;
        }
        self.done()?;
        self.pop(0);
        self.scope.insert(name);
        let span = self.range(start);
        let body_span = self.range(b);
        Ok(json!({
            "kind":kind,"name":name,"span":span,"typeSpan":type_span,"bodySpan":body_span,
            "source":self.fragment(span),"body":self.fragment(body_span),
            "provenance":std::mem::take(&mut self.provenance)
        }))
    }
}

pub(super) fn parse(source: &str) -> Checked<Document> {
    let tokens = scan(source)?;
    let mut reader = Reader {
        source,
        at: 0,
        end: tokens.len(),
        tokens,
        code: String::new(),
        mapping: vec![],
        scope: BTreeSet::new(),
        binders: vec![],
        provenance: vec![],
    };
    if !reader.indent(0) {
        return Err(reader.error("Expected a pinned Lean import"));
    }
    reader.end = reader.line_end();
    reader.expect("import")?;
    reader.expect(IMPORT)?;
    reader.done()?;
    let mut declarations = vec![];
    while reader.at < reader.tokens.len() {
        reader.end = reader.tokens.len();
        if !reader.indent(0) || declarations.len() >= 256 {
            return Err(reader.error("Expected a top-level declaration within the import limit"));
        }
        reader.end = (reader.at + 1..reader.tokens.len())
            .find(|i| reader.tokens[*i].indent == 0)
            .unwrap_or(reader.tokens.len());
        declarations.push(reader.declaration()?);
    }
    if declarations.is_empty() {
        return Err(reader.error("No mathematical declarations"));
    }
    reader.gap(source.len());
    Ok(Document {
        code: reader.code,
        declarations,
        mapping: reader.mapping,
    })
}
