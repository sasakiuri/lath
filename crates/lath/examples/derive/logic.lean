theorem autoExchangeConjuncts (P Q Unused : Prop) : P ∧ Q ↔ Q ∧ P :=
  Iff.intro
    (fun pair : P ∧ Q => And.intro (And.right pair) (And.left pair))
    (fun pair : Q ∧ P => And.intro (And.right pair) (And.left pair))

theorem autoBothDirections (P Q : Prop) (link : P ↔ Q) : (P → Q) ∧ (Q → P) :=
  And.intro (Iff.mp link) (Iff.mpr link)

theorem autoExchangeAlternatives (P Q : Prop) (either : P ∨ Q) : Q ∨ P :=
  Or.elim either
    (fun hp : P => Or.inr hp)
    (fun hq : Q => Or.inl hq)

theorem autoConcludeByCases (P Q R : Prop) (either : P ∨ Q)
    (send : P → R) (keep : Q → R) : R :=
  Or.elim either
    (fun hp : P => send hp)
    (fun hq : Q => keep hq)

theorem autoContraposition (P Q : Prop) : (P → Q) → ¬Q → ¬P :=
  fun (send : P → Q) (denied : ¬Q) (hp : P) => denied (send hp)

theorem autoContradiction (P : Prop) (yes : P) (no : ¬P) : False :=
  no yes

theorem autoEliminateFalse (P Extra : Prop) (impossible : False) : P :=
  False.elim impossible

theorem autoIntroduceDoubleNegation (P : Prop) : P → ¬¬P :=
  fun (hp : P) (denied : ¬P) => denied hp

theorem autoEliminateDoubleNegation (P : Prop) : ¬¬P → P :=
  fun twice : ¬¬P => Classical.byContradiction twice
