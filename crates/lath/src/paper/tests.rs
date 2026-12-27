use super::*;
use crate::{modules, settings::Settings};

#[test]
fn escapes_text_and_pins_the_index() {
    let data = br#"[1,"books",[["Entry","A. Author\\input{x}^^31"]]]"#;
    let digest = sha256(data);
    let path = format!("refs/books.{digest}.bib");
    let receipt = json!({"settings":{"bibliography":path}, "inputs":{&path:&digest}});
    let loaded = Bibliography::load(&receipt, Some(data)).unwrap().unwrap();
    assert_eq!(loaded.info["sha256"], digest);
    assert_eq!(loaded.info["resourceSha256"], digest);
    assert_eq!(loaded.index["Entry"], 0);
    assert!(Bibliography::load(&receipt, None).is_err());
    assert!(Bibliography::load(&receipt, Some(&data[1..])).is_err());
    let dangerous = format!(
        "{}{}",
        loaded.entries[0].1, "\\end{document} %$ ^~_#&\n\u{0}🎓"
    );
    let safe = latex::text(&dangerous);
    assert!(safe.is_ascii());
    for needle in [r"\input", r"\end", "^^", "\n", "\u{0}"] {
        assert!(!safe.contains(needle));
    }
    for needle in [
        r"\textbackslash{}",
        r"\%",
        r"\#",
        r"\_",
        r"\&",
        r"\$",
        r"\{",
        r"\}",
        r"\textasciitilde{}",
        r"\textasciicircum{}",
        "U+1F393",
    ] {
        assert!(safe.contains(needle));
    }
}

fn manuscript(source: &str) -> Unit {
    let path = "Example.lath".to_owned();
    let mut views = modules::Linked::new();
    let mut linked = modules::link_retaining(
        &[modules::Package {
            path: "",
            sources: &BTreeMap::from([(path.clone(), source.to_owned())]),
            settings: &Settings::default(),
        }],
        None,
        Some(&mut views),
    )
    .unwrap();
    let name = "Example".to_owned();
    let (source, resolution) = views.remove(&name).unwrap();
    Unit {
        name,
        path,
        source,
        resolution,
        link: linked["modules"][0].take(),
    }
}

#[test]
fn retains_typed_operations_and_origins() {
    // The standalone example mentions a private definition in the last
    // lemma. Keep that lemma private as well when linking it as a module.
    let sets = include_str!("../../examples/explicit/sets.lath").replace(
        "lemma positiveComposition",
        "private lemma positiveComposition",
    );
    for source in [
        sets.as_str(),
        include_str!("../../examples/explicit/witnesses.lath"),
        include_str!("../../examples/explicit/algebra.lath"),
        include_str!("../../examples/explicit/logic.lath"),
        include_str!("../../../../examples/semantic/larger.lath"),
    ] {
        let units = [manuscript(source)];
        let graph = Graph::new(&units[0]);
        let graphs = [graph];
        let index = Index::bind(&graphs, None).unwrap();
        let states = claims::assess(None, &units, &[], 512).unwrap();
        let mut paper = render::document(&graphs, &index, &states).unwrap();
        html::attach(
            &graphs,
            &index,
            &states,
            &json!({"snapshot":"test"}),
            None,
            &mut paper,
        )
        .unwrap();
        let page = field(&paper, "html");
        let ranges = paper["htmlRanges"]["formulas"].as_array().unwrap();
        assert_eq!(ranges.len(), paper["formulas"].as_array().unwrap().len());
        let graph = &graphs[0];
        let mut expected = graph.unit.resolution["mir"]["edges"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|e| {
                matches!(
                    field(e, "role"),
                    "proposition"
                        | "formula"
                        | "body"
                        | "conclusion"
                        | "witness"
                        | "expression"
                        | "left"
                        | "right"
                )
            })
            .map(|e| (field(e, "from"), field(e, "role"), field(e, "to")))
            .collect::<BTreeSet<_>>();
        let tex = field(&paper, "tex");
        assert_eq!(paper["verified"], false);
        assert!(!expected.is_empty());
        for (i, row) in paper["formulas"].as_array().unwrap().iter().enumerate() {
            let id = field(row, "id");
            assert!(expected.remove(&(field(row, "owner"), field(row, "role"), id)));
            assert_eq!(row["source"], json!(graph.range(id)));
            assert_eq!(row["type"], graph.nodes[id]["type"]);
            let [a, b]: Span = serde_json::from_value(row["generated"].clone()).unwrap();
            assert_eq!(&tex[a..b], field(row, "tex"));
            let [lo, hi]: Span = serde_json::from_value(ranges[i].clone()).unwrap();
            let math = &page[lo..hi];
            assert!(math.starts_with("<math ") && math.ends_with("</math>"));
            assert!(math.contains(&format!(r#"data-node="{id}""#)));
            assert!(math.contains(&format!(r#"data-formula="{i}""#)));
        }
        assert_eq!(expected, BTreeSet::new());
        if source.contains("positiveImage") {
            for symbol in ["⊆", "∩", "∪", "↑", "∘"] {
                assert!(page.contains(&format!("<mo>{symbol}</mo>")), "{symbol}");
            }
            for expression in [
                r"(A \subseteq B)",
                r"(A \cap B)",
                r"(C \cup B)",
                r"(\uparrow n : \mathbb{R})",
                r"(\mathrm{raiseReal} \circ \mathrm{embedNatural})(n)",
            ] {
                assert!(tex.contains(expression), "{expression}");
            }
        }
    }
}
