use super::*;
use std::{fs, path::Path};

#[test]
fn public_manuscripts() {
    fn visit(dir: &Path, files: &mut Vec<std::path::PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let kind = entry.file_type().unwrap();
            if kind.is_dir() {
                visit(&entry.path(), files);
            } else if kind.is_file() && entry.path().extension().is_some_and(|s| s == "lath") {
                files.push(entry.path());
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = vec![
        root.join("../../benchmarks/sandwich.lath"),
        root.join("../../benchmarks/two_steps.lath"),
    ];
    for (dir, minimum) in [
        ("../../examples", 10),
        ("../../benchmarks/fixtures/explicit", 5),
        ("examples", 12),
    ] {
        let prior = files.len();
        visit(&root.join(dir), &mut files);
        assert!(
            files.len() >= prior + minimum,
            "{dir} is missing public examples"
        );
    }
    files.sort();
    for file in files {
        let source = fs::read_to_string(&file).unwrap();
        let first = format(&source).unwrap_or_else(|e| panic!("{file:?} {e:?}"));
        assert_eq!(format(&first).unwrap(), first, "{file:?}");
        // Every individual LF in this stress variant enters as a CRLF.
        let windows = source.replace("\r\n", "\n").replace('\n', "\r\n");
        assert_eq!(
            format(&windows).unwrap(),
            first.replace("\r\n", "\n").replace('\n', "\r\n"),
            "{file:?}"
        );
    }
}

#[test]
fn unary_minus_preserves_the_operand_and_comment_boundary() {
    let source =
        "lemma signed\r\nshow - - 3 - - 2 = 5 -- two signs\r\nproof\r\nby reflexivity\r\nend\r\n";
    let first = format(source).unwrap();
    assert!(first.contains("show - -3 - -2 = 5  -- two signs\r\n"));
    assert_eq!(format(&first).unwrap(), first);
    let examples = include_str!("../../../../docs/milestones/Integers.lath");
    assert_eq!(format(examples).unwrap(), examples);
}

#[test]
fn roles_and_grouping() {
    let source = r#"module Demo . Rule
import Study . Set
define calc ( n :ℕ )=n×n
define above :Set ℕ={ x|0<calc(x) }
lemma lt
let eq ,succ: ℕ
let P :ℕ→Prop
assume h:∀n∈ℕ,∃m∈ℕ,P(n)→P(m)
assume known:¬¬P(0)→P((eq+succ)·eq)
show ¬¬P(0)→P((eq+succ)·eq)
proof
by known
end
lemma succ
let eq,x:ℕ
assume named:∀n:ℕ,n=n
show calc(eq)×x=calc(eq)×x
proof
by Lean named ( calc ( eq ) × x )
end
equation value:(↑0 :ℝ)=(↑0: ℝ)
reference Demo . lt"#;
    let expected = r#"module Demo.Rule
import Study.Set
define calc(n : ℕ) = n * n
define above : Set ℕ = {x | 0 < calc x}
lemma lt
  let eq, succ ∈ ℕ
  let P : ℕ → Prop
  assume h : ∀ n : ℕ, ∃ m : ℕ, P n → P m
  assume known : ¬¬P 0 → P ((eq + succ) * eq)
  show ¬¬P 0 → P ((eq + succ) * eq)
proof
  by known
end
lemma succ
  let eq, x ∈ ℕ
  assume named : ∀ n : ℕ, n = n
  show calc eq * x = calc eq * x
proof
  by Lean named (calc (eq) × x)
end
equation value : (↑0 : ℝ) = (↑0 : ℝ)
reference Demo.lt"#;
    assert_eq!(format(source).unwrap(), expected);
    for (input, output) in [
        ("f(x)", "f x"),
        ("f(x+y)", "f (x + y)"),
        ("(g∘f)(x)", "(g ∘ f) x"),
        ("f(x:ℕ)", "f (x : ℕ)"),
        ("f((x))", "f ((x))"),
        ("x+(y+z)", "x + (y + z)"),
        ("(x+y)^2", "(x + y) ^ 2"),
    ] {
        let source = format!("equation e:{input}=z");
        assert_eq!(
            format(&source).unwrap(),
            format!("equation e : {output} = z")
        );
    }
    // A method, an explicitly named witness and a contextual keyword never
    // stand in for one another. Resolution checks local collisions separately.
    for reason in [
        "symmetry",
        "Lean symmetry",
        "Lean lt",
        "calc",
        "rfl",
        "?calc",
        "sorry",
        "admit",
    ] {
        let source = format!("lemma eq\nshow ⊥\nproof\nby  {reason}\nend");
        assert!(format(&source)
            .unwrap()
            .contains(&format!("  by {reason}\n")));
    }
}

#[test]
fn attachments_and_line_endings() {
    let source = concat!(
        "  -- 🦀 <=\t\r\n",
        "title  \"Proofs -- \\\"and\\\"  prose\"\r\n",
        "author  \"Éva  X.  \"\n",
        "prose \"e\u{301}  ≤  é -- by auto\"-- unchanged\r\n",
        " \t\r\n",
        "lemma example\n  let x:ℕ\r\nshow x=x\nproof\r\n",
        "calc -- calc\r\n x=x by reflexivity -- π  \n",
        "\t-- continuation\r\n=x by reflexivity\n end -- end",
    );
    let expected = concat!(
        "  -- 🦀 <=\t\r\n",
        "title \"Proofs -- \\\"and\\\"  prose\"\r\n",
        "author \"Éva  X.  \"\n",
        "prose \"e\u{301}  ≤  é -- by auto\"  -- unchanged\r\n",
        "\r\n",
        "lemma example\n  let x ∈ ℕ\r\n  show x = x\nproof\r\n",
        "  calculation  -- calc\r\n    x = x  by reflexivity  -- π  \n",
        "\t-- continuation\r\n      = x  by reflexivity\nend  -- end",
    );
    assert_eq!(format(source).unwrap(), expected);
    assert_eq!(format(expected).unwrap(), expected);
}

#[test]
fn branches_and_calculations() {
    let canonical = include_str!("../../../../examples/split_bound.lath");
    let raw = canonical
        .replace("case strict inequality", "case lt")
        .replace("case equality", "case eq")
        .replace("calculation", "calc")
        .replace('≤', "<=")
        .replace("  ", " ");
    assert_eq!(format(&raw).unwrap(), canonical);
    let canonical = include_str!("../../../../examples/step_bound.lath");
    let raw = canonical
        .replace("case successor", "case succ")
        .replace("  ", "\t");
    assert_eq!(format(&raw).unwrap(), canonical);
    for canonical in [
        include_str!("../../../../examples/semantic/larger.lath"),
        include_str!("../../examples/explicit/logic.lath"),
    ] {
        let raw = canonical
            .lines()
            .map(str::trim_start)
            .collect::<Vec<_>>()
            .join("\n");
        let expected = canonical
            .trim_end()
            .replace("∀ x ∈", "∀ x :")
            .replace("∃ y ∈", "∃ y :");
        assert_eq!(format(&raw).unwrap(), expected);
    }
    let raw = concat!(
        "lemma t\nlet n:ℕ\nlet x:ℝ\nassume a:x=x+0\nassume b:x+0=(↑n:ℝ)\n",
        "assume c:(↑n:ℝ)=x\nshow x=x\nproof\ncalc\nx=x+0 by auto\n",
        "x+0=(↑n:ℝ) by b\n(↑n:ℝ)=x by c\n=x by reflexivity\nend"
    );
    let output = format(raw).unwrap();
    assert!(output.contains("    x        = x + 0  by automatic reasoning\n"));
    let columns: Vec<_> = output
        .lines()
        .filter(|line| line.contains(" by "))
        .map(|line| line.chars().position(|ch| ch == '=').unwrap())
        .collect();
    assert_eq!(columns, [13; 4]);
    assert!(output.contains("    x + 0    = (↑n : ℝ)  by b"));
    assert!(output.contains("    (↑n : ℝ) = x  by c"));
}

#[test]
fn rejects_changed_material() {
    let source = "prose \"Claim\"\r\nlemma value\nlet a,b:ℝ\nassume h:a<=b\nshow a<=b -- note\nproof\nby h\nend";
    let original = manuscript(source).unwrap();
    let plan = layout::plan(&original);
    let expected = format(source).unwrap();
    for changed in [
        expected.replace("show a ≤", "show a <"),
        expected.replace("h : a ≤ b", "h : b ≤ a"),
        expected.replace("a, b", "b, a"),
        expected.replace("by h", "by Lean h"),
        expected.replace("by h", "by ?h"),
        expected.replace('≤', "<="),
        expected.replace("show a ≤ b", "show (a ≤ b)"),
        expected.replace(" -- note\nproof", "\nproof -- note"),
        expected.replace("note", "other"),
        expected.replace("Claim", "claim"),
        expected.replace("\r\n", "\n"),
        format!("{expected}\n"),
    ] {
        let parsed = manuscript(&changed).unwrap();
        let err = compare(&original, &plan, &parsed).unwrap_err();
        assert!(err.message.starts_with("format.changed"), "{changed}");
    }
}

#[test]
fn invalid_or_excessive_input() {
    for source in [
        "equation e : x < = y",
        "equation matrix : A[1, 2] = B",
        "equation tensor : u ⊗ v = v",
        "equation chain : x = y = z",
        "lemma t\nshow ⊥\nproof\ncalc\n= 1 by ?x\nend",
        "lemma t\nshow ⊥\nproof\nby auto extra\nend",
        "lemma reserved\nassume auto : ⊥\nshow ⊥\nproof\nby auto\nend",
        "prose \"unsupported\"\r-- missing LF",
        "prose \"valid\"\n-- invalid\u{2028}line break",
        "",
    ] {
        assert!(
            format(source)
                .unwrap_err()
                .message
                .starts_with("format.syntax"),
            "{source:?}"
        );
    }
    // A short input can still expand beyond the bound through alignment.
    let raw = format!(
        "lemma bound\nshow x=x\nproof\ncalc\n{}=x by h\n{}end",
        "x".repeat(8192),
        "=x by h\n".repeat(512)
    );
    assert!(format(&raw)
        .unwrap_err()
        .message
        .starts_with("format.limit"));
}
