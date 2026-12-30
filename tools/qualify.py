"""Run reviewed public qualification suites or check a pinned evidence file."""

import argparse
import hashlib
import importlib
import json
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

POLICY = ("docs/evaluation.md", "docs/release/v1.0.0.md", "docs/milestones/README.md")


@dataclass(frozen=True)
class Suite:
    module: str
    cases: tuple[str, ...]  # Class.method, in reviewed execution order
    inputs: tuple[str, ...]
    binaries: tuple[str, ...] = ()
    executables: tuple[str, ...] = ()


RUST_INPUTS = (
    "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "crates/lath/Cargo.toml",
    "crates/lath/src/completion.rs",
    "crates/lath/src/definition.rs", "crates/lath/src/lib.rs",
    "crates/lath/src/baseline.rs", "crates/lath/src/core_compare.rs",
    "crates/lath/src/correspondence.rs", "crates/lath/src/target_mir.rs",
    "crates/lath/src/settings.rs", "crates/lath/src/worker.rs",
    "crates/lath/src/source.rs", "crates/lath/src/term.rs",
    "crates/lath/src/evidence.rs", "crates/lath/src/parser.rs",
    "crates/lath/src/derive/mod.rs", "crates/lath/src/derive/plan.rs",
    "crates/lath/src/derive/simplify.rs",
    "crates/lath/src/derive/logic.rs", "crates/lath/src/derive/chains.rs",
    "crates/lath/src/derive/algebra.rs", "crates/lath/src/derive/normalize.rs",
    "crates/lath/src/explicit/mod.rs", "crates/lath/src/explicit/blocks.rs",
    "crates/lath/src/explicit/emit.rs", "crates/lath/src/explicit/reasons.rs",
    "crates/lath/src/closure.rs", "crates/lath/src/correspondence/audit.rs",
    "crates/lath/src/incremental.rs", "crates/lath/src/incremental/graph.rs",
    "crates/lath/src/incremental/proof.rs", "crates/lath/src/incremental/tests.rs",
    "crates/lath/src/incremental/ticket.rs",
    "crates/lath/src/isolation.rs", "crates/lath/src/mir/premises.rs",
    "crates/lath/src/lean_import.rs", "crates/lath/src/lean_import/syntax.rs",
    "crates/lath/src/conversion/natural.rs", "crates/lath/src/conversion/presentation.rs",
    "crates/lath/src/conversion/reading_tests.rs",
    "crates/lath/src/conversion.rs", "crates/lath/src/conversion/surface.rs",
    "crates/lath/src/mir/mod.rs", "crates/lath/src/mir/document.rs", "crates/lath/src/mir/library.rs",
    "crates/lath/src/mir/library/lookup.rs", "crates/lath/src/mir/library/citation.rs",
    "backends/lean/Library.lean",
    "crates/lath/src/mir/library/algebra.rs", "crates/lath/src/mir/library/finite.rs",
    "crates/lath/src/mir/library/dimensions.rs",
    "crates/lath/src/mir/library/read.rs", "crates/lath/src/mir/library/parameters.rs",
    "crates/lath/src/mir/explicit/mod.rs", "crates/lath/src/mir/explicit/expression.rs",
    "crates/lath/src/mir/explicit/terms.rs", "backends/lean/formal/Arguments.lean.in",
    "crates/lath/src/mir/proof.rs", "crates/lath/src/mir/expression.rs",
    "crates/lath/src/mir/diagnostics.rs", "crates/lath/src/mir/logic.rs",
    "crates/lath/src/mir/obligations.rs", "crates/lath/src/mir/scalar.rs",
    "crates/lath/src/mir/replacement.rs",
    "crates/lath/src/module_files.rs", "crates/lath/src/modules.rs",
    "crates/lath/src/package_environment.rs", "crates/lath/package-imports.sha256",
    "crates/lath/src/packages/mod.rs", "crates/lath/src/packages/files.rs",
    "crates/lath/src/packages/write.rs", "crates/lath/src/packages/tests.rs",
    "crates/lath/src/paper.rs", "crates/lath/src/paper/claims.rs",
    "crates/lath/src/paper/claims/projection.rs", "crates/lath/src/paper/claims/tests.rs",
    "crates/lath/src/paper/latex.rs", "crates/lath/src/paper/render.rs",
    "crates/lath/src/paper/html.rs", "crates/lath/src/paper/html/mathml.rs",
    "crates/lath/src/paper/html/reading.css", "crates/lath/src/paper/preview.rs",
    "crates/lath/src/paper/tests.rs",
    "crates/lath/src/packages/buffers.rs",
    "crates/lath/src/packages/input.rs", "crates/lath/src/service.rs",
    "crates/lath/src/service/choices.rs",
    "crates/lath/src/service/cli.rs", "crates/lath/src/service/wire.rs",
    "crates/lath/src/service/diagnostics.rs", "crates/lath/src/service/select.rs",
    "crates/lath/src/service/inequality.rs",
    "crates/lath/src/service/trial.rs", "crates/lath/src/service/compare.rs",
    "crates/lath/src/project_conversion.rs",
    "crates/lath/src/project_conversion/layout.rs",
    "crates/lath/src/project_conversion/tests.rs",
    "crates/lath/src/packages/repair.rs",
    "crates/lath/src/packages/repair/storage.rs",
    "crates/lath/src/packages/repair/tests.rs",
    "crates/lath/src/service/repair.rs",
    "crates/lath/src/lint.rs",
    "crates/lath/src/lint/advice.rs",
    "crates/lath/src/lint/mandatory.rs", "tests/lint/Errors.lath",
    "crates/lath/src/lint/project.rs",
    "crates/lath/src/lint/proof.rs",
    "crates/lath/src/service/lint.rs",
    "crates/lath/src/service/testing.rs",
    "crates/lath/src/service/testing/comparison.rs",
    "crates/lath/src/service/testing/controls.rs",
    "crates/lath/src/service/testing/inventory.rs",
    "crates/lath/src/service/testing/sampling.rs",
    "crates/lath/src/formatter.rs",
    "crates/lath/src/formatter/layout.rs",
    "crates/lath/src/formatter/tests.rs",
    "crates/lath/src/service/format.rs",
    "crates/lath/src/service/setup.rs",
    "crates/lath/src/service/article.rs",
    "crates/lath/src/service/actions.rs",
    "crates/lath/src/service/actions/exchange.rs",
    "crates/lath/src/service/actions/prove.rs",
    "crates/lath/src/service/actions/simplify.rs",
    "crates/lath/src/service/actions/tests.rs",
    "crates/lath/src/service/assess.rs",
    "crates/lath/src/service/assess/proof.rs",
    "crates/lath/src/service/assess/stages.rs",
    "crates/lath/src/service/assess/tests.rs",
    "crates/lath/src/service/ci.rs",
    "crates/lath/src/service/lsp.rs",
    "crates/lath/src/service/lsp/jobs.rs",
    "crates/lath/src/service/lsp/project.rs",
    "crates/lath/src/service/lsp/project/impact.rs",
    "crates/lath/src/service/lsp/quickfix.rs",
    "crates/lath/src/service/lsp/rpc.rs",
    "crates/lath/src/service/lsp/text.rs",
    "crates/lath/src/service/lsp/views.rs",
    "crates/lath/src/search.rs", "docs/specification/theorem-index.json",
    "docs/protocol.md", "lakefile.toml",
    "docs/specification/grammar.toml", "lean-toolchain", "lake-manifest.json",
    "backends/lean/Main.lean", "backends/lean/Search.lean",
)
PUBLIC_MANUSCRIPTS = (
    "examples/larger.lath", "examples/split_bound.lath", "examples/step_bound.lath",
    "examples/strict_bound.lath", "examples/successor.lath",
    "examples/semantic/clearly.lath", "examples/semantic/larger.lath",
    "examples/semantic/maps.lath", "examples/semantic/methods.lath",
    "examples/semantic/reasoning.lath",
    "benchmarks/fixtures/explicit/larger.lath",
    "benchmarks/fixtures/explicit/split_bound.lath",
    "benchmarks/fixtures/explicit/step_bound.lath",
    "benchmarks/fixtures/explicit/strict_bound.lath",
    "benchmarks/fixtures/explicit/successor.lath",
)

CONVERSION_INPUTS = (
    *RUST_INPUTS, *PUBLIC_MANUSCRIPTS,
    "crates/lath/tests/conversion.rs", "crates/lath/tests/common/lean_inputs.rs",
    "crates/lath/tests/common/explicit_inputs.rs", "crates/lath/tests/explicit.rs",
    "crates/lath/tests/lean_import.rs", "crates/lath/examples/correspondence/fixtures.rs",
    "crates/lath/examples/explicit/logic.lath", "crates/lath/examples/explicit/sets.lath",
    "crates/lath/examples/explicit/witnesses.lath", "crates/lath/examples/explicit/algebra.lath",
    "tests/test_syntax.py", "tests/test_import.py", "tests/qualification_import.py",
    "tests/qualification_explicit.py", "docs/specification/conversion.md",
    "docs/specification/lean-import.md", "docs/specification/explicit.md",
    "docs/specification/audit.md", "docs/specification/correspondence.md",
    "docs/specification/README.md", "docs/adr/0002-semantic-preservation.md",
    "docs/rust-worker.md", "docs/mathlib-sample.md",
    "examples/larger.lean", "examples/split_bound.lean", "examples/step_bound.lean",
    "examples/strict_bound.lean", "examples/successor.lean",
)
CONVERSION_BINARIES = (
    ".lake/build/lib/lean/backends/lean/Search.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
    ".lake/packages/mathlib/Mathlib/Logic/Basic.lean",
    ".lake/packages/mathlib/Mathlib/Data/Set/Basic.lean",
    ".lake/packages/mathlib/Mathlib/Data/Nat/Prime/Basic.lean",
    ".lake/packages/mathlib/Mathlib/Algebra/Group/Basic.lean",
    ".lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Exp.lean",
)

DERIVATION_INPUTS = (
    *RUST_INPUTS, *PUBLIC_MANUSCRIPTS,
    "crates/lath/examples/common/requests.rs",
    "crates/lath/examples/derive_probe.rs", "crates/lath/examples/derive/logic.lath",
    "crates/lath/examples/derive/logic.lean", "crates/lath/examples/explicit/logic.lath",
    "crates/lath/examples/explicit/sets.lath", "crates/lath/examples/explicit/witnesses.lath",
    "docs/specification/derivations.md", "docs/specification/explicit.md",
    "docs/specification/catalog.md", "docs/specification/lowering.md", "docs/naming.md",
    "tests/qualification_explicit.py", "tests/test_normalize.py", "tests/spec_catalog.py",
    "tools/spec_catalog.py", "tests/test_vocabulary.py", "tests/test_reasons.py",
    "tests/test_check.py", "tests/test_syntax.py", "benchmarks/completion.py",
    "lath/algebra.py", "lath/backend.py", "lath/chains.py", "lath/check.py",
    "lath/definitions.py", "lath/editor.py", "lath/inference.py", "lath/mir.py",
    "lath/model.py", "lath/normalize.py", "lath/rules.py", "lath/syntax.py",
    "lath/terms.py", "lath/verify.py", "lath/vocabulary.py",
)


SERVICE_INPUTS = (
    *DERIVATION_INPUTS, "crates/lath/src/main.rs", "README.md",
    "tests/qualification_modules.py", "tests/test_editor.py", "tests/test_backend.py",
    "tests/test_natural_editor.py", "lath/server.py", "lath/__init__.py", "lath/__main__.py",
    "examples/larger.lean", "examples/strict_bound.lean", "examples/split_bound.lean",
    "examples/successor.lean", "examples/step_bound.lean", "examples/semantic/methods.lean",
    "docs/validation.md", "docs/reasons.md", "docs/completion.md", "docs/branches.md",
    "docs/mir.md", "docs/specification/service.schema.json", "docs/specification/service.md",
    "docs/specification/toolchain.md", "docs/specification/completion.md",
    "docs/specification/project.md", "docs/specification/readings.md",
    "docs/specification/mir.md", "docs/adr/0002-semantic-preservation.md",
)


# Dispatch is code reviewable. Never import a module or execute a command from
# the ledger, a manifest, a report or an arbitrary command-line argument.
SUITES = {
    "E01": Suite(
        "tools.test_roadmap",
        (
            "RoadmapTests.test_cli_summary_full_json_and_lookup",
            "RoadmapTests.test_graph_export",
            "RoadmapTests.test_invalid_graphs",
            "RoadmapTests.test_only_done_satisfies_dependencies",
            "RoadmapTests.test_parallel_work_remaining_weight_and_ties",
            "RoadmapTests.test_schema_status_and_evidence_checks",
        ),
        ("tools/roadmap.py",),
    ),
    "K01": Suite(
        "tests.qualification_backend",
        (
            "QualificationBackendTests.test_complete_live_evidence",
            "QualificationBackendTests.test_frame_faults_and_recovery",
            "QualificationBackendTests.test_invalid_request_recovery",
            "QualificationBackendTests.test_partial_evidence_rejected",
        ),
        (
            "lean-toolchain", "lake-manifest.json", "lakefile.toml", "docs/protocol.md",
            "backends/lean/Main.lean", "backends/lean/Search.lean",
            "lath/algebra.py", "lath/backend.py", "lath/chains.py", "lath/check.py",
            "lath/definitions.py", "lath/inference.py", "lath/mir.py", "lath/model.py",
            "lath/normalize.py", "lath/rules.py", "lath/syntax.py", "lath/terms.py",
            "lath/verify.py", "lath/vocabulary.py",
        ),
        binaries=(
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("lake", "lean"),
    ),
    "U01": Suite(
        "tests.qualification_settings",
        (
            "SettingsTests.test_defaults",
            "SettingsTests.test_discovery",
            "SettingsTests.test_fingerprints",
            "SettingsTests.test_invalid_manifests",
            "SettingsTests.test_paths",
            "SettingsTests.test_policy",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs",
            "docs/specification/project.md", "docs/specification/toolchain.md",
        ),
        binaries=("target/release/lath-preview",),
    ),
    "S02": Suite(
        "tests.qualification_mir",
        (
            "MirTests.test_all_productions",
            "MirTests.test_binders_and_scope",
            "MirTests.test_coverage_and_identity",
            "MirTests.test_invalid_graphs",
            "MirTests.test_paper_and_proof",
            "MirTests.test_public_manuscripts",
            "MirTests.test_typed_expressions",
        ),
        (
            "tools/specification.py", "tools/spec_catalog.py", "tools/spec_mir.py",
            "tools/spec_mir_expr.py", "docs/mir.md", "docs/specification/language.md",
            "docs/specification/catalog.md", "docs/specification/grammar.toml",
            "docs/specification/judgments.toml", "docs/specification/mir.md",
            *PUBLIC_MANUSCRIPTS,
        ),
    ),
    "S03": Suite(
        "tests.qualification_scope",
        (
            "ScopeTests.test_baseline",
            "ScopeTests.test_branches",
            "ScopeTests.test_definitions",
            "ScopeTests.test_dependencies",
            "ScopeTests.test_judgments",
            "ScopeTests.test_quantifiers",
            "SubstitutionTests.test_seeded_substitution",
        ),
        (
            "tools/specification.py", "tools/spec_catalog.py", "tools/spec_mir.py",
            "tools/spec_mir_expr.py", "tools/spec_scope.py", "tools/substitution.py",
            "tests/substitution_controls.py", "docs/specification/scope.md",
            "docs/specification/language.md", "docs/specification/catalog.md",
            "docs/specification/grammar.toml", "docs/specification/judgments.toml",
            "docs/specification/mir.md", "examples/larger.lath",
            "examples/split_bound.lath", "examples/step_bound.lath",
        ),
    ),
    "D01": Suite(
        "tests.qualification_paper",
        (
            "PaperTests.test_bibliography",
            "PaperTests.test_displays",
            "PaperTests.test_duplicate_targets",
            "PaperTests.test_formal_identity",
            "PaperTests.test_headings",
            "PaperTests.test_links",
            "PaperTests.test_snapshot",
            "PaperTests.test_unverified",
        ),
        (
            "tools/specification.py", "tools/spec_catalog.py", "tools/spec_mir.py",
            "tools/spec_mir_expr.py", "tools/spec_paper.py", "docs/specification/paper.md",
            "docs/specification/language.md", "docs/specification/catalog.md",
            "docs/specification/grammar.toml", "docs/specification/judgments.toml",
            "docs/specification/mir.md",
        ),
    ),
    "D02": Suite(
        "tests.qualification_typesetting",
        (
            "TypesettingTests.test_checked_paper",
            "TypesettingTests.test_conditions",
            "TypesettingTests.test_escape",
            "TypesettingTests.test_invalid_links",
            "TypesettingTests.test_qualified_names",
            "TypesettingTests.test_rust_controls",
            "TypesettingTests.test_unavailable",
        ),
        (
            *RUST_INPUTS, "crates/lath/examples/paper_probe.rs",
            "crates/lath/examples/paper/Base.lath", "crates/lath/examples/paper/Result.lath",
            "crates/lath/examples/paper/Claims.lath", "crates/lath/examples/explicit/sets.lath",
            "crates/lath/examples/explicit/logic.lath", "crates/lath/examples/explicit/witnesses.lath",
            "crates/lath/examples/explicit/algebra.lath", "examples/semantic/larger.lath",
            "tests/qualification_modules.py", "tools/specification.py", "tools/spec_catalog.py",
            "tools/spec_mir.py", "tools/spec_mir_expr.py", "tools/spec_paper.py",
            "docs/specification/paper.md", "docs/specification/typesetting.md",
            "docs/specification/language.md", "docs/specification/catalog.md",
            "docs/specification/judgments.toml", "docs/specification/mir.md",
            "docs/specification/project.md", "docs/specification/modules.md",
            "docs/specification/completion.md", "docs/adr/0002-semantic-preservation.md",
        ),
        binaries=(
            "target/release/examples/paper_probe",
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lean", "pdflatex", "pdftotext"),
    ),
    "K02": Suite(
        "tests.qualification_correspondence",
        (
            "CorrespondenceTests.test_baseline",
            "CorrespondenceTests.test_core",
            "CorrespondenceTests.test_live",
            "CorrespondenceTests.test_resolved",
        ),
        (
            *RUST_INPUTS, "crates/lath/examples/correspondence/fixtures.rs",
            "docs/specification/correspondence.md", "docs/specification/language.md",
            "docs/specification/catalog.md", "docs/specification/lowering.md",
            "docs/adr/0002-semantic-preservation.md",
            "docs/rust-worker.md",
        ),
        binaries=(
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "K03": Suite(
        "tests.qualification_audit",
        (
            "AuditTests.test_closure",
            "AuditTests.test_isolation",
            "AuditTests.test_policy",
            "AuditTests.test_verdicts",
        ),
        (
            *RUST_INPUTS, "crates/lath/examples/correspondence/fixtures.rs",
            "docs/specification/audit.md", "docs/specification/correspondence.md",
            "docs/specification/language.md", "docs/specification/scope.md",
            "docs/adr/0002-semantic-preservation.md",
            "docs/rust-worker.md",
        ),
        binaries=(
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "T01": Suite(
        "tests.qualification_import",
        (
            "ImportTests.test_boundaries",
            "ImportTests.test_live",
            "ImportTests.test_locations",
        ),
        (
            *RUST_INPUTS, "crates/lath/tests/lean_import.rs",
            "crates/lath/tests/common/lean_inputs.rs",
            "docs/specification/lean-import.md", "docs/specification/README.md",
            "docs/specification/audit.md", "docs/spec.md",
            "docs/rust-worker.md", "docs/architecture.md",
            "examples/larger.lean", "examples/split_bound.lean", "examples/step_bound.lean",
            "examples/strict_bound.lean", "examples/successor.lean",
        ),
        binaries=(
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "N02": Suite(
        "tests.qualification_derivations",
        (
            "DerivationTests.test_constraints",
            "DerivationTests.test_live_catalog",
            "DerivationTests.test_logical_inference",
            "DerivationTests.test_normal_forms",
            "DerivationTests.test_premise_selection",
            "DerivationTests.test_public_examples",
            "DerivationTests.test_rust_engine",
        ),
        DERIVATION_INPUTS,
        binaries=(
            "target/release/examples/derive_probe",
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "N03": Suite(
        "tests.qualification_completion",
        (
            "CompletionTests.test_catalog_budget",
            "CompletionTests.test_damaged_premises",
            "CompletionTests.test_explicit_and_guided",
            "CompletionTests.test_inapplicable",
            "CompletionTests.test_incomplete",
            "CompletionTests.test_live_catalog",
            "CompletionTests.test_rust_controls",
        ),
        (
            *DERIVATION_INPUTS, "crates/lath/examples/completion_probe.rs",
            "docs/specification/completion.md", "tests/qualification_derivations.py",
            "tests/completion_cases.py",
        ),
        binaries=(
            "target/release/examples/completion_probe",
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "T02": Suite(
        "tests.qualification_conversion",
        (
            "ConversionTests.test_lean",
            "ConversionTests.test_mathlib",
            "ConversionTests.test_mismatches",
            "ConversionTests.test_preflight",
            "ConversionTests.test_reverse",
        ),
        CONVERSION_INPUTS,
        binaries=CONVERSION_BINARIES,
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "T03": Suite(
        "tests.qualification_readings",
        (
            "ReadingsTests.test_catalog",
            "ReadingsTests.test_comparison",
            "ReadingsTests.test_failures",
            "ReadingsTests.test_integrity",
            "ReadingsTests.test_lean",
            "ReadingsTests.test_reverse",
        ),
        (
            *CONVERSION_INPUTS, "crates/lath/tests/common/readings.json",
            "crates/lath/examples/derive/logic.lath", "crates/lath/examples/derive/logic.lean",
            "crates/lath/tests/readings.rs", "tests/qualification_conversion.py",
            "docs/milestones/NamedPremises.lath", "docs/milestones/NamedPremises.lean",
            "docs/specification/readings.md", "docs/specification/completion.md",
            "docs/specification/derivations.md", "docs/specification/catalog.md",
            "examples/semantic/methods.lean", "tests/spec_catalog.py", "tools/spec_catalog.py",
            "tests/test_vocabulary.py", "lath/algebra.py", "lath/chains.py", "lath/check.py",
            "lath/definitions.py", "lath/inference.py", "lath/model.py", "lath/normalize.py",
            "lath/rules.py", "lath/syntax.py", "lath/terms.py", "lath/vocabulary.py",
        ),
        binaries=CONVERSION_BINARIES,
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "R04": Suite(
        "tests.qualification_explicit",
        (
            "ExplicitTests.test_comparison_controls",
            "ExplicitTests.test_public_equivalence",
            "ExplicitTests.test_rust_controls",
        ),
        (
            *RUST_INPUTS, *PUBLIC_MANUSCRIPTS,
            "crates/lath/examples/explicit_probe.rs", "crates/lath/tests/explicit.rs",
            "crates/lath/tests/common/explicit_inputs.rs",
            "crates/lath/examples/explicit/logic.lath", "crates/lath/examples/explicit/sets.lath",
            "crates/lath/examples/explicit/witnesses.lath", "crates/lath/examples/explicit/algebra.lath",
            "crates/lath/examples/correspondence/fixtures.rs", "tests/test_shortcuts.py",
            "tests/lean_reasons.py", "tests/test_check.py", "tests/test_reasons.py",
            "tests/test_syntax.py", "benchmarks/completion.py", "benchmarks/sandwich.lath",
            "benchmarks/two_steps.lath", "benchmarks/pilot.json", "examples/larger.lean",
            "examples/split_bound.lean", "examples/step_bound.lean",
            "examples/strict_bound.lean", "examples/successor.lean",
            "docs/specification/explicit.md", "docs/specification/language.md",
            "docs/specification/audit.md", "docs/specification/correspondence.md",
            "docs/specification/lowering.md", "docs/specification/catalog.md",
            "docs/adr/0002-semantic-preservation.md",
            "docs/rust-worker.md",
            "lath/algebra.py", "lath/backend.py", "lath/chains.py", "lath/check.py",
            "lath/definitions.py", "lath/editor.py", "lath/inference.py", "lath/mir.py",
            "lath/model.py", "lath/normalize.py", "lath/rules.py", "lath/syntax.py",
            "lath/terms.py", "lath/verify.py", "lath/vocabulary.py",
        ),
        binaries=(
            "target/release/examples/explicit_probe",
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "R03": Suite(
        "tests.qualification_rust_worker",
        (
            "QualificationRustWorkerTests.test_live_restart_and_python_agreement",
            "QualificationRustWorkerTests.test_transport_faults_and_restarts",
        ),
        (
            *RUST_INPUTS, "crates/lath/examples/worker_probe.rs", "tests/worker_peer.py",
            "docs/rust-worker.md",
            "lath/algebra.py", "lath/backend.py", "lath/chains.py", "lath/check.py",
            "lath/definitions.py", "lath/inference.py", "lath/mir.py", "lath/model.py",
            "lath/normalize.py", "lath/rules.py", "lath/syntax.py", "lath/terms.py",
            "lath/verify.py", "lath/vocabulary.py",
        ),
        binaries=(
            "target/release/examples/worker_probe",
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "R01": Suite(
        "tests.qualification_parser",
        (
            "ParserTests.test_documents",
            "ParserTests.test_expressions",
            "ParserTests.test_malformed",
            "ParserTests.test_productions",
            "ParserTests.test_recovery",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "docs/specification/parser.md",
            "tests/qualification_mir.py", "tools/specification.py", "tools/spec_catalog.py",
            "tools/spec_mir.py", "tools/spec_mir_expr.py", "docs/specification/language.md",
            "docs/specification/judgments.toml", *PUBLIC_MANUSCRIPTS,
        ),
        binaries=("target/release/lath-preview",),
        executables=("cargo", "rustc"),
    ),
    "R02": Suite(
        "tests.qualification_lowering",
        (
            "LoweringTests.test_ambiguity_and_casts",
            "LoweringTests.test_branches",
            "LoweringTests.test_capture",
            "LoweringTests.test_declarations",
            "LoweringTests.test_obligations",
            "LoweringTests.test_public_graphs",
            "LoweringTests.test_source_identity",
            "ReferenceTests.test_reference_benchmarks",
            "ReferenceTests.test_reference_documents",
            "ReferenceTests.test_reference_holes",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "docs/specification/lowering.md",
            "docs/specification/scope.md", "docs/specification/judgments.toml",
            "docs/specification/language.md", "docs/specification/mir.md",
            "docs/specification/catalog.md", "tests/qualification_mir.py",
            "tests/lowering_reference.py", "tools/specification.py", "tools/spec_catalog.py",
            "tools/spec_mir.py", "tools/spec_mir_expr.py", "tools/spec_scope.py",
            "tools/substitution.py", "benchmarks/completion.py", "benchmarks/sandwich.lath",
            "benchmarks/two_steps.lath", *PUBLIC_MANUSCRIPTS,
            "lath/algebra.py", "lath/backend.py", "lath/chains.py", "lath/check.py",
            "lath/definitions.py", "lath/editor.py", "lath/inference.py", "lath/mir.py",
            "lath/model.py", "lath/normalize.py", "lath/rules.py", "lath/syntax.py",
            "lath/terms.py", "lath/verify.py", "lath/vocabulary.py",
        ),
        binaries=("target/release/lath-preview",),
        executables=("cargo", "rustc"),
    ),
    "N01": Suite(
        "tests.qualification_search",
        (
            "SearchTests.test_budgets",
            "SearchTests.test_lean_signatures",
            "SearchTests.test_negative_controls",
            "SearchTests.test_pending_evidence",
            "SearchTests.test_public_goals",
            "SearchTests.test_three_processes",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "docs/specification/theorem-index.md",
            "tests/search_cases.py",
            "tests/IndexSignatures.lean", "tests/index_signatures.py",
            "lath/terms.py", "tools/spec_mir.py", "tools/spec_mir_expr.py",
            "tools/specification.py", "tools/spec_catalog.py", "docs/specification/catalog.md",
            "docs/specification/language.md", "docs/specification/lowering.md",
        ),
        binaries=(
            "target/release/lath-preview",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean", "git"),
    ),
    "U02": Suite(
        "tests.qualification_lint",
        (
            "LintTests.test_advisories",
            "LintTests.test_configuration",
            "LintTests.test_dependencies",
            "LintTests.test_evidence",
            "LintTests.test_mandatory",
            "LintTests.test_policy",
            "LintTests.test_qualified_names",
            "LintTests.test_rust_controls",
            "LintTests.test_snapshot",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "tests/qualification_modules.py",
            "tests/lint/Warnings.lath", "tests/lint/Clean.lath", "docs/specification/typesetting.md",
            "docs/specification/toolchain.md", "docs/specification/project.md",
            "docs/specification/lint.md", "docs/specification/service.schema.json",
            "docs/specification/service.md", "docs/adr/0003-unified-toolchain.md",
        ),
        binaries=(
            "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "U03": Suite(
        "tests.qualification_mathematics",
        (
            "MathematicalTests.test_classes",
            "MathematicalTests.test_failures",
            "MathematicalTests.test_inventory",
            "MathematicalTests.test_lean_errors",
            "MathematicalTests.test_project",
            "MathematicalTests.test_qualified_names",
            "MathematicalTests.test_rust_controls",
            "MathematicalTests.test_standalone",
            "MathematicalTests.test_transports",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "tests/qualification_modules.py",
            "tests/mathematical/pass.json", "tests/mathematical/fail.json",
            "crates/lath/examples/project_conversion/Seed.lath", "docs/specification/typesetting.md",
            "docs/specification/testing.md", "docs/specification/project.md",
            "docs/specification/toolchain.md", "docs/specification/service.schema.json",
            "docs/specification/service.md", "docs/adr/0003-unified-toolchain.md",
        ),
        binaries=(
            "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "U04": Suite(
        "tests.qualification_ci",
        (
            "CiTests.test_cancellation",
            "CiTests.test_diamond",
            "CiTests.test_named_cases",
            "CiTests.test_project",
            "CiTests.test_stage_controls",
            "CiTests.test_stale",
            "CiTests.test_standalone",
            "ToolchainTests.test_article",
            "ToolchainTests.test_commands",
            "ToolchainTests.test_compatibility",
            "ToolchainTests.test_conversions",
            "ToolchainTests.test_manuscript",
            "ToolchainTests.test_setup",
            "ToolchainTests.test_steps",
            "ToolchainTests.test_streams",
        ),
        (
            *SERVICE_INPUTS, "tests/qualification_toolchain.py", "tests/qualification_service.py",
            "tests/qualification_editor.py", "tests/qualification_repairs.py",
            "tests/qualification_packages.py", "tests/qualification_settings.py",
            "tests/mathematical/pass.json", "tests/mathematical/fail.json",
            "tests/rust_differential.py", "benchmarks/syntax.py",
            "docs/specification/ci.md", "docs/specification/setup.md", "docs/specification/actions.md",
            "docs/specification/formatting.md", "docs/specification/lsp.md",
            "docs/specification/language.md", "docs/specification/typesetting.md",
            "docs/specification/README.md", "docs/specification/testing.md",
            "docs/specification/paper.md", "tools/spec_mir.py", "tools/spec_mir_expr.py",
            "tools/specification.py", "docs/specification/repairs.md",
            "docs/specification/repair-storage.md", "docs/adr/0003-unified-toolchain.md",
        ),
        binaries=(
            "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean", "ps"),
    ),
    "A01": Suite(
        "tests.qualification_service",
        (
            "ServiceTests.test_baselines",
            "ServiceTests.test_branch_views",
            "ServiceTests.test_draft",
            "ServiceTests.test_environment",
            "ServiceTests.test_guides",
            "ServiceTests.test_locked_project",
            "ServiceTests.test_protocol",
            "ServiceTests.test_public",
            "ServiceTests.test_python_oracle",
            "ServiceTests.test_recovery",
            "ServiceTests.test_repair",
            "ServiceTests.test_roundtrip",
            "ServiceTests.test_rust_controls",
            "ServiceTests.test_schema",
            "ServiceTests.test_semantics",
            "ServiceTests.test_shared_views",
        ),
        (
            *SERVICE_INPUTS,
        ),
        binaries=(
            "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "A04": Suite(
        "tests.qualification_editor",
        (
            "EditorTests.test_layout",
            "EditorTests.test_lsp",
            "EditorTests.test_project",
            "EditorTests.test_public",
            "EditorTests.test_rejections",
            "EditorTests.test_rust_controls",
        ),
        (
            *SERVICE_INPUTS, "tests/qualification_service.py",
            "docs/specification/formatting.md", "docs/specification/lsp.md",
            "docs/specification/language.md", "docs/specification/typesetting.md",
            "docs/specification/README.md", "docs/specification/testing.md",
            "docs/specification/paper.md", "tools/spec_mir.py", "tools/spec_mir_expr.py",
            "tools/specification.py", "benchmarks/sandwich.lath", "benchmarks/two_steps.lath",
            "crates/lath/examples/explicit/algebra.lath",
            "crates/lath/examples/paper/Base.lath", "crates/lath/examples/paper/Claims.lath",
            "crates/lath/examples/paper/Result.lath",
            "crates/lath/examples/project_conversion/Seed.lath",
            "crates/lath/examples/project_conversion/Base.lath",
            "crates/lath/examples/project_conversion/Tools.lath",
            "crates/lath/examples/project_conversion/Conclusion.lath",
        ),
        binaries=(
            "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "A02": Suite(
        "tests.qualification_repairs",
        (
            "RepairTests.test_aliases",
            "RepairTests.test_byte_preservation",
            "RepairTests.test_cancellation",
            "RepairTests.test_draft",
            "RepairTests.test_project",
            "RepairTests.test_rejections",
            "RepairTests.test_rust_controls",
            "RepairTests.test_transcript",
            "RepairTests.test_writers",
        ),
        (
            *SERVICE_INPUTS, "tests/qualification_service.py",
            "docs/specification/repair-storage.md", "docs/specification/repairs.md",
            "docs/adr/0003-unified-toolchain.md",
        ),
        binaries=(
            "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean", "ps"),
    ),
    "A03": Suite(
        "tests.qualification_incremental",
        (
            "IncrementalTests.test_edits",
            "IncrementalTests.test_integrity",
            "IncrementalTests.test_project",
            "IncrementalTests.test_tickets",
        ),
        (
            *RUST_INPUTS, "crates/lath/tests/incremental.rs",
            "docs/specification/incremental.md", "docs/specification/modules.md",
            "docs/specification/project.md", "docs/specification/audit.md",
            "docs/specification/explicit.md", "docs/specification/derivations.md",
            "docs/specification/catalog.md", "docs/specification/toolchain.md",
            "docs/architecture.md", "docs/adr/0002-semantic-preservation.md",
        ),
        binaries=(
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lean"),
    ),
    "P03": Suite(
        "tests.qualification_project_conversion",
        (
            "ProjectConversionTests.test_expansion",
            "ProjectConversionTests.test_rejections",
            "ProjectConversionTests.test_roundtrip",
            "ProjectConversionTests.test_rust_controls",
            "ProjectConversionTests.test_tampering",
        ),
        (
            *RUST_INPUTS, "crates/lath/examples/project_conversion_probe.rs",
            "crates/lath/examples/project_conversion/Seed.lath",
            "crates/lath/examples/project_conversion/Base.lath",
            "crates/lath/examples/project_conversion/Tools.lath",
            "crates/lath/examples/project_conversion/Conclusion.lath",
            "crates/lath/examples/project_conversion/Expected.lean",
            "tests/qualification_modules.py", "tests/qualification_packages.py",
            "tests/qualification_settings.py", "docs/specification/project-conversion.md",
            "docs/specification/project.md", "docs/specification/modules.md",
            "docs/specification/readings.md", "docs/specification/conversion.md",
            "docs/specification/lean-import.md", "docs/specification/audit.md",
            "docs/specification/correspondence.md", "docs/specification/paper.md",
            "docs/adr/0002-semantic-preservation.md", "docs/adr/0003-unified-toolchain.md",
        ),
        binaries=(
            "target/release/examples/project_conversion_probe", ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lake", "lean"),
    ),
    "P02": Suite(
        "tests.qualification_packages",
        (
            "PackageTests.test_active_environment",
            "PackageTests.test_child_lock",
            "PackageTests.test_conflicts",
            "PackageTests.test_dependency_changes",
            "PackageTests.test_init",
            "PackageTests.test_lock_mutations",
            "PackageTests.test_namespace",
            "PackageTests.test_paths",
            "PackageTests.test_publication",
            "PackageTests.test_relocation",
            "PackageTests.test_rust_controls",
            "PackageTests.test_snapshot",
            "PackageTests.test_standalone",
            "PackageTests.test_toolchain",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "tests/package_imports.lean",
            "tests/qualification_settings.py", "tests/qualification_modules.py",
            "docs/specification/project.md", "docs/specification/toolchain.md",
            "docs/specification/modules.md", "docs/adr/0003-unified-toolchain.md",
        ),
        binaries=(
            "target/release/lath-preview",
            ".lake/build/lib/lean/backends/lean/Search.olean",
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
        ),
        executables=("cargo", "rustc", "lean"),
    ),
    "P01": Suite(
        "tests.qualification_modules",
        (
            "ModuleTests.test_ambiguity",
            "ModuleTests.test_cycles",
            "ModuleTests.test_diamond",
            "ModuleTests.test_exports",
            "ModuleTests.test_file_identity",
            "ModuleTests.test_import_order",
            "ModuleTests.test_namespace",
            "ModuleTests.test_paper_and_conjecture",
            "ModuleTests.test_path_boundaries",
            "ModuleTests.test_private_references",
            "ModuleTests.test_read_only",
            "ModuleTests.test_structure_ownership",
        ),
        (
            *RUST_INPUTS, "crates/lath/src/main.rs", "docs/specification/modules.md",
            "docs/specification/language.md", "docs/specification/project.md",
            "docs/specification/catalog.md", "docs/specification/lowering.md",
        ),
        binaries=("target/release/lath-preview",),
        executables=("cargo", "rustc"),
    ),
}

# Exercise the installed host against the complete, unchanged U04 inventory.
SUITES["A05"] = Suite(
    "tests.qualification_distribution",
    (
        "ArchiveTests.test_collision",
        "ArchiveTests.test_oracle",
        "ArchiveTests.test_trace",
        "DistributionTests.test_offline",
        "DistributionTests.test_project",
        "DistributionTests.test_shared",
        "DistributionTests.test_substitution",
        "DistributionTests.test_tree",
    ),
    (
        *SUITES["U04"].inputs, "tests/qualification_ci.py", "tools/install.py", "Makefile",
        "LICENSE", "docs/baseline/python-oracle-979aec4.tar.gz", "docs/installation.md",
        "docs/licenses/Lean-runtime.txt",
        "docs/licenses/libuv/LICENSE",
        "docs/licenses/libuv/LICENSE-extra",
        "docs/licenses/libuv/inet-license.txt",
        "docs/licenses/libuv/tree-license.txt",
        "docs/licenses/mimalloc/LICENSE",
    ),
    binaries=(
        "target/distribution/release/lath-preview",
        ".lake/build/lib/lean/backends/lean/Search.olean",
        ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
    ),
    executables=(*SUITES["U04"].executables, "strace"),
)


SUITES["Q01"] = Suite(
    "tests.qualification_contracts",
    (
        "ContractTests.test_coverage",
        "ContractTests.test_dispositions",
        "ContractTests.test_inventory",
        "ContractTests.test_references",
        "ContractTests.test_walkthrough",
    ),
    (
        *SUITES["A05"].inputs, "docs/milestones/tasks.toml", "docs/release/contracts.md",
        "docs/release/coverage.md", "docs/release/scope.md", "docs/baseline/8e7b9c5.md",
        "docs/mathlib-sample.md", "docs/spec.md", "docs/specification/audit.md",
        "docs/specification/conversion.md", "docs/specification/correspondence.md",
        "docs/specification/incremental.md", "docs/specification/judgments.toml",
        "docs/specification/lean-import.md", "docs/specification/lint.md",
        "docs/specification/modules.md", "docs/specification/parser.md",
        "docs/specification/project-conversion.md", "docs/specification/scope.md",
        "docs/specification/theorem-index.md", "docs/release/public-contracts.sha256",
    ),
    binaries=SUITES["A05"].binaries,
    executables=SUITES["A05"].executables,
)


SCALAR_INPUTS = (
    *RUST_INPUTS, "crates/lath/src/main.rs", "crates/lath/examples/derive_probe.rs",
    "crates/lath/examples/common/requests.rs", "crates/lath/tests/real_scalars.rs",
    "docs/specification/real-scalars.md", "docs/specification/mir.md",
    "docs/specification/correspondence.md", "docs/specification/lean-import.md",
    "docs/specification/audit.md", "docs/milestones/formal-math.md",
    "tools/specification.py", "tools/spec_catalog.py", "tools/spec_mir.py",
    "tools/spec_mir_expr.py", "lath/backend.py", "tests/formal_scalars.py",
    "tests/qualification_explicit.py", "tests/test_check.py", "tests/test_reasons.py",
    "benchmarks/completion.py",
)
SCALAR_BINARIES = ("target/release/lath-preview", "target/release/examples/derive_probe")

SUITES["OA01"] = Suite(
    "tests.qualification_oa01",
    (
        "HalfEnvelope.test_checked_cases",
        "HalfEnvelope.test_extra_positivity",
        "HalfEnvelope.test_missing_branch_and_denominator",
    ),
    (
        *SCALAR_INPUTS, "docs/milestones/HalfEnvelope.lath", "docs/milestones/HalfEnvelope.lean",
        "tests/formal/EnvelopeSamples.lean",
    ),
    binaries=SCALAR_BINARIES,
    executables=("lean", "lake"),
)

SUITES["RP01"] = Suite(
    "tests.qualification_rp01",
    (
        "SquareBound.test_absolute_value_calculation",
        "SquareBound.test_explicit_parameters",
        "SquareBound.test_missing_or_reversed_premises",
    ),
    (*SCALAR_INPUTS, "docs/milestones/SquareBound.lath", "docs/milestones/SquareBound.lean"),
    binaries=SCALAR_BINARIES,
    executables=("lean", "lake"),
)

FORMAL_PROJECT_INPUTS = (
    "tools/formal_projects.py", "tests/formal_reference.py", "tests/formal_audit.py",
    "tests/test_formal_projects.py", "tests/test_formal_audit.py",
    "backends/lean/formal/Inspect.lean", "lath/backend.py", "tests/qualification_explicit.py",
    "tests/test_check.py", "tests/test_reasons.py", "benchmarks/completion.py",
    "docs/formal-builds.md", "docs/milestones/formal-math.md",
    "docs/specification/audit.md", "docs/specification/correspondence.md",
)
FORMAL_TOOLS = ("git", "lean", "lake", "comparator", "landrun", "lean4export")

SUITES["OA02"] = Suite(
    "tests.qualification_oa02",
    (
        "Daugavet.test_foreign_lock",
        "Daugavet.test_missing_target_or_changed_settings",
        "Daugavet.test_reference",
    ),
    FORMAL_PROJECT_INPUTS, executables=FORMAL_TOOLS,
)

SUITES["RP02"] = Suite(
    "tests.qualification_rp02",
    (
        "InvariantSubspace.test_foreign_lock",
        "InvariantSubspace.test_missing_target_or_changed_settings",
        "InvariantSubspace.test_reference",
    ),
    FORMAL_PROJECT_INPUTS, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)

LIBRARY_INPUTS = tuple(dict.fromkeys((
    *SCALAR_INPUTS, *FORMAL_PROJECT_INPUTS, "crates/lath/tests/library_proofs.rs",
    "tests/formal/Alternatives.lath", "tests/formal_candidate.py", "tests/formal_proofs.py",
    "tests/test_formal_proofs.py", "docs/specification/library-proofs.md",
)))
ISP_INPUTS = (
    *LIBRARY_INPUTS, "docs/milestones/isp-hilbert-spaces/Solution.lath",
    "docs/milestones/isp-hilbert-spaces/NOTICE", "docs/milestones/SquareBound.lath",
    "docs/evidence/RP02-reference.json", "docs/evidence/RP02-proofs.json",
)
DAUGAVET_INPUTS = (
    *LIBRARY_INPUTS, "docs/milestones/Daugavet/Main.lath", "docs/milestones/HalfEnvelope.lath",
    "docs/evidence/OA02-reference.json", "docs/evidence/OA02-proofs.json",
)

SUITES["RP03"] = Suite(
    "tests.qualification_rp03",
    (
        "Contradiction.test_forbidden_imports_and_admissions",
        "Contradiction.test_invariant_space",
        "Contradiction.test_project_scalar",
        "Contradiction.test_swapped_exclusions_and_extra_premise",
    ),
    ISP_INPUTS, binaries=SCALAR_BINARIES, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)

SUITES["RP04"] = Suite(
    "tests.qualification_rp04",
    (
        "Solution.test_all_three_proofs",
        "Solution.test_concrete_and_existential_spaces",
        "Solution.test_forbidden_imports_and_admissions",
    ),
    ISP_INPUTS, binaries=SCALAR_BINARIES, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)

SUITES["RP05"] = Suite(
    "tests.qualification_rp05",
    (
        "FinalOperator.test_consumers_and_structures",
        "FinalOperator.test_finite_substitution_and_missing_density",
        "FinalOperator.test_hidden_dependency_and_escapes",
    ),
    (*ISP_INPUTS, "docs/milestones/isp-hilbert-spaces/Minimal/Main.lath",
     "docs/evidence/RP02-support.json"),
    binaries=SCALAR_BINARIES, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)

SUITES["OA03"] = Suite(
    "tests.qualification_oa03",
    (
        "DaugavetMain.test_forbidden_imports_and_admissions",
        "DaugavetMain.test_project_scalar",
        "DaugavetMain.test_same_subspace",
        "DaugavetMain.test_witness_premise_and_instance",
    ),
    DAUGAVET_INPUTS, binaries=SCALAR_BINARIES, executables=FORMAL_TOOLS,
)

SUITES["OA04"] = Suite(
    "tests.qualification_oa04",
    (
        "ExactModuli.test_all_three_proofs",
        "ExactModuli.test_forbidden_imports_and_admissions",
        "ExactModuli.test_modulus_and_strict_positivity",
        "ExactModuli.test_quantifiers_and_closure",
    ),
    (*DAUGAVET_INPUTS, "docs/milestones/Daugavet/ExactModuli.lath",
     "docs/evidence/OA02-support.json"),
    binaries=SCALAR_BINARIES, executables=FORMAL_TOOLS,
)


EXPLICIT_LIBRARY_INPUTS = (
    "tools/formal_declarations.py", "tools/formal_import.py", "tools/recover_library.py",
    "backends/lean/formal/Closure.lean.in", "backends/lean/formal/Declarations.lean",
    "tests/formal_inventory.py", "tests/formal_emission.py", "tests/formal_library.py",
    "tests/formal_witnesses.py", "tests/test_formal_declarations.py", "tests/test_formal_import.py",
    "tests/test_formal_inventory.py", "tests/test_formal_emission.py", "tests/test_formal_library.py",
    "docs/evidence/formal-inventories.md", "docs/evidence/FM3-observers.json",
    "docs/specification/explicit-arguments.md",
    "crates/lath/tests/explicit_arguments.rs", "tests/formal/Family.lath",
)

FINITE_INPUTS = (
    *ISP_INPUTS, *EXPLICIT_LIBRARY_INPUTS, "tests/qualification_rp05.py",
    "docs/evidence/RP02-library.json", "docs/evidence/RP02-support.json",
    "docs/evidence/RP03-candidate.json", "docs/evidence/RP03.txt",
    "docs/evidence/RP05-candidate.json", "docs/evidence/RP05.txt",
    *(f"docs/milestones/isp-hilbert-spaces/Minimal/{m}.lath" for m in (
        "Blocks", "Slots", "Lemma1", "Lemma2Setup", "Lemma2Reach", "Lemma2Split", "Lemma2", "Main")),
)

SUITES["RP06"] = Suite(
    "tests.qualification_rp06",
    (
        "FiniteConstruction.test_all_declarations_and_consumers",
        "FiniteConstruction.test_changed_norm_bound",
        "FiniteConstruction.test_wrong_index",
    ),
    FINITE_INPUTS, binaries=SCALAR_BINARIES, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)


TOWER_INPUTS = (
    *FINITE_INPUTS,
    *(f"docs/milestones/isp-hilbert-spaces/Minimal/{m}.lath" for m in (
        "Tower", "Construction", "Limit")),
)

SUITES["RP07"] = Suite(
    "tests.qualification_rp07",
    (
        "TowerConstruction.test_all_declarations_and_consumers",
        "TowerConstruction.test_missing_limit_estimate",
        "TowerConstruction.test_unavailable_tower_field",
    ),
    TOWER_INPUTS, binaries=SCALAR_BINARIES, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)


COMPLETE_INPUTS = ("tests/formal_complete.py", "tests/test_formal_complete.py")

SUITES["RP08"] = Suite(
    "tests.qualification_rp08",
    (
        "First.test_complete_solution",
        "First.test_hidden_original",
        "First.test_missing_support",
        "First.test_square_parameters",
        "First.test_stale_tower",
        "Second.test_independent_rebuild",
    ),
    (*TOWER_INPUTS, *COMPLETE_INPUTS),
    binaries=SCALAR_BINARIES, executables=(*FORMAL_TOOLS, "nanoda_bin"),
)


BOUNDS_INPUTS = (
    *DAUGAVET_INPUTS, *EXPLICIT_LIBRARY_INPUTS,
    "docs/evidence/OA02-library.json", "docs/evidence/OA02-support.json",
    "docs/evidence/OA03-candidate.json", "docs/evidence/OA03.txt",
    "docs/evidence/OA04-candidate.json", "docs/evidence/OA04.txt",
    *(f"docs/milestones/Daugavet/{m}.lath" for m in (
        "Model", "Clipping", "LowerBounds", "Slices", "Diameter", "UpperBounds",
        "EquivalentNorm", "ExactModuli")),
)

SUITES["OA05"] = Suite(
    "tests.qualification_oa05",
    (
        "DaugavetBounds.test_all_declarations_and_consumers",
        "DaugavetBounds.test_changed_one_sided_bound",
        "DaugavetBounds.test_dropped_infinite_dimension",
    ),
    BOUNDS_INPUTS, binaries=SCALAR_BINARIES, executables=FORMAL_TOOLS,
)


CONCENTRATION_INPUTS = (
    *BOUNDS_INPUTS,
    *(f"docs/milestones/Daugavet/{m}.lath" for m in (
        "SliceCharacterization", "Multipliers", "TailEstimates", "SignAverages",
        "HeavyTails", "ProductModels", "WholeBallCoefficients", "ProductSeparation",
        "WholeBallConcentration", "Recovery")),
)

SUITES["OA06"] = Suite(
    "tests.qualification_oa06",
    (
        "Concentration.test_all_declarations_and_consumers",
        "Concentration.test_changed_tail_estimate",
        "Concentration.test_stale_import",
    ),
    CONCENTRATION_INPUTS, binaries=SCALAR_BINARIES, executables=FORMAL_TOOLS,
)


CONSTRUCTION_INPUTS = (
    *CONCENTRATION_INPUTS,
    *(f"docs/milestones/Daugavet/{m}.lath" for m in (
        "FiniteCoordinates", "ProductOperators", "ProductApproximation", "Joining",
        "Enlargement", "MeasureDistance", "Stages", "ClosedUnion", "LimitingSlices")),
)

SUITES["OA07"] = Suite(
    "tests.qualification_oa07",
    (
        "Construction.test_all_declarations_and_consumers",
        "Construction.test_missing_probability_instance",
        "Construction.test_reversed_slice_witness",
    ),
    CONSTRUCTION_INPUTS, binaries=SCALAR_BINARIES, executables=FORMAL_TOOLS,
)


SUITES["OA09"] = Suite(
    "tests.qualification_oa09",
    (
        "EquationCopies.test_private_splitters",
        "Nonvanishing.test_entry",
        "Nonvanishing.test_import_boundary",
        "Nonvanishing.test_non_strict",
        "Nonvanishing.test_pole_exclusion",
    ),
    (
        *LIBRARY_INPUTS, "tests/formal/Splitters.lean.in", "tools/formal_nonvanishing.py", "tests/test_formal_nonvanishing.py",
        "tests/formal_nonvanishing.py", "tests/formal_large.py", "tests/formal_origins.py",
        "backends/lean/formal/Imports.lean", "backends/lean/formal/Origins.lean",
        "docs/milestones/DirichletL/Character.lath", "docs/milestones/DirichletL/Nonvanishing.lath",
    ),
    binaries=("target/release/lath-preview",), executables=FORMAL_TOOLS,
)


ZETA_INPUTS = (
    *LIBRARY_INPUTS, "tools/formal_zeta.py", "tests/test_formal_zeta.py",
    "tests/formal_interval.py", "tools/formal_declarations.py",
    "tests/formal_origins.py", "backends/lean/formal/Origins.lean",
    "backends/lean/formal/Imports.lean", "backends/lean/formal/Declarations.lean",
    "docs/milestones/zeta23/Solution.lath", "docs/evidence/RP02-reference.json",
)

SUITES["RP09"] = Suite(
    "tests.qualification_rp09",
    (
        "Interval.test_cumulative_is_a_different_theorem",
        "Interval.test_foreign_objects",
        "Interval.test_import_boundary",
        "Interval.test_interval",
        "Interval.test_strict_positivity_threshold_and_count",
    ),
    ZETA_INPUTS, binaries=("target/release/lath-preview",),
    executables=(*FORMAL_TOOLS, "nanoda_bin"),
)


# This independently replayable checkpoint retains the upstream library.
# Only RP10 can close the full project-local reproduction.
SUITES["RP10-entry"] = Suite(
    "tests.qualification_zeta_entry",
    (
        "Entry.test_altered_bound",
        "Entry.test_import_boundary",
        "Entry.test_missing_target",
        "Entry.test_targets",
    ),
    (*ZETA_INPUTS, "tests/formal_results.py", "tests/test_formal_results.py",
     "docs/milestones/zeta23/Results.lath", "docs/evidence/RP09-challenge.jsonl",
     "docs/evidence/RP09-candidate.json", "tests/zeta-landrun.sh"),
    binaries=("target/release/lath-preview",), executables=(*FORMAL_TOOLS, "nanoda_bin"),
)


SUITES["OA08"] = Suite(
    "tests.qualification_oa08",
    (
        "First.test_complete_solution",
        "First.test_hidden_original",
        "First.test_incomplete_roster",
        "First.test_missing_slice_witness",
        "First.test_stale_coordinates",
        "Second.test_independent_rebuild",
    ),
    (*CONSTRUCTION_INPUTS, *COMPLETE_INPUTS),
    binaries=SCALAR_BINARIES, executables=FORMAL_TOOLS,
)


SUITES["H01"] = Suite(
    "tests.qualification_h01",
    (
        "ProofChoices.test_both_kernel_operands_and_default",
        "ProofChoices.test_branch_and_snapshot_identity",
        "ProofChoices.test_cli_and_unwritten_rejections",
        "ProofChoices.test_incomplete_choices_and_product_sign",
        "ProofChoices.test_no_proof_payload_or_rank",
    ),
    (*SERVICE_INPUTS, "docs/specification/actions.md", "docs/milestones/features.md"),
    binaries=(
        "target/release/lath-preview", ".lake/build/lib/lean/backends/lean/Search.olean",
        ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean",
    ),
    executables=("lake", "lean"),
)


SUITES["H02"] = Suite(
    "tests.qualification_h02",
    (
        "ReasonActions.test_calculation_and_partial_suggestions",
        "ReasonActions.test_checked_second_premise",
        "ReasonActions.test_other_holes_stay_open",
        "ReasonActions.test_stale_cancelled_and_forged",
    ),
    (*SUITES["H01"].inputs, "tests/qualification_h01.py", "tests/qualification_editor.py",
     "tests/qualification_service.py", "tools/spec_mir.py", "tools/spec_mir_expr.py",
     "tools/specification.py", "docs/specification/lsp.md"),
    binaries=SUITES["H01"].binaries, executables=SUITES["H01"].executables,
)


REPLACEMENT_INPUTS = (
    *SCALAR_INPUTS, "crates/lath/tests/replacement.rs", "docs/specification/language.md",
    "docs/specification/directed-equality.md", "docs/specification/conversion.md",
    "docs/milestones/features.md", "docs/milestones/DirectedEquality.lath",
    "docs/milestones/DirectedEquality.lean", "tests/test_specification.py", "tests/test_mir.py",
)
REPLACEMENT_BINARIES = (*SCALAR_BINARIES, ".lake/build/lib/lean/backends/lean/Search.olean",
                        ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Basic.olean")

SUITES["W01"] = Suite(
    "tests.qualification_w01",
    (
        "DirectedEquality.test_both_checked_endpoints",
        "DirectedEquality.test_inspection",
        "DirectedEquality.test_lean_rejection_and_changed_operand",
        "DirectedEquality.test_scope_and_selection",
    ),
    REPLACEMENT_INPUTS, binaries=REPLACEMENT_BINARIES, executables=("lean", "lake"),
)


SIMPLIFICATION_INPUTS = (
    *dict.fromkeys((*REPLACEMENT_INPUTS, *SERVICE_INPUTS)),
    "docs/milestones/Simplification.lath", "docs/milestones/Simplification.lean",
    "docs/specification/simplification.md", "tests/qualification_h01.py", "tests/qualification_w01.py",
)

SUITES["W02"] = Suite(
    "tests.qualification_w02",
    (
        "Simplification.test_both_endpoints",
        "Simplification.test_cli_numeric_argument_and_stale_revision",
        "Simplification.test_every_prefix",
        "Simplification.test_false_identity",
    ),
    SIMPLIFICATION_INPUTS, binaries=REPLACEMENT_BINARIES, executables=("lean", "lake"),
)


INTEGER_INPUTS = tuple(dict.fromkeys((
    *SIMPLIFICATION_INPUTS, "crates/lath/tests/integers.rs",
    "docs/milestones/Integers.lath", "docs/milestones/Integers.lean",
    "docs/specification/integers.md", "docs/specification/catalog.md",
    "docs/specification/derivations.md", "docs/specification/paper.md",
    "tests/qualification_parser.py", "tests/qualification_mir.py",
)))

SUITES["M01"] = Suite(
    "tests.qualification_m01",
    (
        "Integers.test_both_endpoints",
        "Integers.test_kernel_controls",
        "Integers.test_paper",
        "Integers.test_rejected_domains",
    ),
    INTEGER_INPUTS, binaries=REPLACEMENT_BINARIES, executables=("lean", "lake"),
)


RATIONAL_INPUTS = (
    *INTEGER_INPUTS, "tests/qualification_m01.py", "crates/lath/tests/rationals.rs",
    "docs/milestones/Rationals.lath", "docs/milestones/Rationals.lean",
    "docs/specification/rationals.md",
)

SUITES["M02"] = Suite(
    "tests.qualification_m02",
    (
        "Rationals.test_both_endpoints",
        "Rationals.test_kernel_controls",
        "Rationals.test_open_and_rejected",
        "Rationals.test_paper",
    ),
    RATIONAL_INPUTS, binaries=REPLACEMENT_BINARIES, executables=("lean", "lake"),
)


DIVISION_INPUTS = tuple(dict.fromkeys((
    *RATIONAL_INPUTS, *SUITES["H02"].inputs, "tests/qualification_h02.py",
    "tests/qualification_l01.py", "tests/qualification_m02.py", "docs/milestones/RealDivision.lath",
    "docs/milestones/RealDivision.lean", "docs/milestones/research.md",
    "docs/specification/lsp.md",
)))

SUITES["AR01"] = Suite(
    "tests.qualification_ar01",
    (
        "RealDivision.test_display",
        "RealDivision.test_kernel_controls",
        "RealDivision.test_premises",
        "RealDivision.test_roundtrip",
    ),
    DIVISION_INPUTS, binaries=SUITES["H02"].binaries, executables=("lean", "lake"),
)


SUITES["IQ01"] = Suite(
    "tests.qualification_iq01",
    (
        "SignedOrder.test_display",
        "SignedOrder.test_kernel_controls",
        "SignedOrder.test_missing_signs",
        "SignedOrder.test_roundtrip",
    ),
    (*DIVISION_INPUTS, "docs/milestones/SignedOrder.lath", "docs/milestones/SignedOrder.lean"),
    binaries=SUITES["H02"].binaries, executables=("lean", "lake"),
)


SUITES["AR02"] = Suite(
    "tests.qualification_ar02",
    (
        "PolynomialIdentities.test_bounds",
        "PolynomialIdentities.test_counterexamples",
        "PolynomialIdentities.test_identity",
        "PolynomialIdentities.test_inspection",
    ),
    tuple(dict.fromkeys((
        *DIVISION_INPUTS, "docs/milestones/Polynomials.lath", "docs/milestones/Polynomials.lean",
        "docs/milestones/LeastSquares.lean", "tests/formal_polynomials.py",
    ))),
    binaries=SUITES["H02"].binaries, executables=("lean", "lake"),
)


LOCAL_FACT_INPUTS = (
    *SIMPLIFICATION_INPUTS, "docs/milestones/LocalFacts.lath", "docs/milestones/LocalFacts.lean",
)

SUITES["L01"] = Suite(
    "tests.qualification_l01",
    (
        "LocalFacts.test_exact_calc_and_nested_proof",
        "LocalFacts.test_sibling_scopes",
        "LocalFacts.test_unsupported_before_submission",
    ),
    LOCAL_FACT_INPUTS, binaries=REPLACEMENT_BINARIES, executables=("lean", "lake"),
)


SUITES["L02"] = Suite(
    "tests.qualification_l02",
    (
        "NamedPremises.test_both_endpoints",
        "NamedPremises.test_reject_invalid_operands",
        "NamedPremises.test_selective_fallback",
        "NamedPremises.test_swapped_operands",
    ),
    (
        *dict.fromkeys((*LOCAL_FACT_INPUTS, *SUITES["T03"].inputs)),
        "tests/qualification_l01.py", "tests/qualification_readings.py",
    ),
    binaries=tuple(dict.fromkeys((*REPLACEMENT_BINARIES, *CONVERSION_BINARIES))),
    executables=("cargo", "rustc", "lean", "lake"),
)


SUITES["J01"] = Suite(
    "tests.qualification_j01",
    (
        "Navigation.test_follow_proof",
        "Navigation.test_isolation",
        "Navigation.test_qualified_values",
        "Navigation.test_stale_input",
        "Navigation.test_visibility",
    ),
    (
        *dict.fromkeys((*SERVICE_INPUTS, *SUITES["P03"].inputs)),
        "tests/qualification_editor.py", "tests/qualification_service.py",
        "tests/qualification_project_conversion.py",
        "docs/specification/lsp.md", "docs/milestones/features.md",
    ),
    binaries=SUITES["H01"].binaries, executables=SUITES["H01"].executables,
)


SUITES["J02"] = Suite(
    "tests.qualification_j02",
    (
        "Buffers.test_duplicate_package",
        "Buffers.test_recovery",
        "Buffers.test_two_buffers",
        "Impact.test_cancel_and_redact",
        "Impact.test_changed_route_and_removal",
        "Impact.test_matches_clean_checks",
    ),
    (*SUITES["J01"].inputs, "tests/qualification_j01.py"),
    binaries=SUITES["J01"].binaries, executables=SUITES["J01"].executables,
)


SUITES["O05"] = Suite(
    "tests.qualification_o05",
    (
        "Reading.test_claims",
        "Reading.test_escaping_and_failure",
        "Reading.test_keyboard_and_parity",
        "Reading.test_missing_destination",
        "Reading.test_publication",
        "Reading.test_rust_controls",
    ),
    (
        *dict.fromkeys((*SUITES["D02"].inputs, *SUITES["J01"].inputs)),
        "tests/qualification_typesetting.py",
    ),
    binaries=tuple(dict.fromkeys((*SUITES["D02"].binaries, *SUITES["J01"].binaries))),
    executables=("cargo", "rustc", "lake", "lean", "chromium"),
)


SUITES["O09"] = Suite(
    "tests.qualification_o09",
    (
        "Live.test_assumptions_and_request_boundary",
        "Live.test_cancel_and_supersede",
        "Live.test_imported_frontier",
        "Live.test_live_changes",
        "Live.test_missing_and_changed_statement",
        "Live.test_worker_recovery",
    ),
    (
        *dict.fromkeys((*SUITES["O05"].inputs, *SUITES["J02"].inputs)),
        "tests/qualification_o05.py",
        "tests/qualification_j02.py",
    ),
    binaries=SUITES["O05"].binaries,
    executables=(*SUITES["O05"].executables, "ps"),
)


FUNCTION_INPUTS = tuple(dict.fromkeys((
    *SCALAR_INPUTS, *FORMAL_PROJECT_INPUTS, "tests/formal_proofs.py",
    "tests/formal_functions.py", "crates/lath/tests/library_proofs.rs",
    "docs/specification/library-proofs.md", "docs/milestones/Composition.lath",
    "docs/milestones/Composition.lean",
)))


SUITES["TY01"] = Suite(
    "tests.qualification_ty01",
    (
        "Functions.test_capture_and_unbound_levels",
        "Functions.test_composition",
        "Functions.test_domains_and_origins",
        "Functions.test_reordering_and_changed_universe",
        "Functions.test_swapped_domain",
    ),
    FUNCTION_INPUTS, binaries=("target/release/lath-preview",), executables=("lean",),
)


SUITES["TY02"] = Suite(
    "tests.qualification_ty02",
    (
        "Pointwise.test_arbitrary_input",
        "Pointwise.test_fresh_scope",
        "Pointwise.test_one_chosen_input",
        "Pointwise.test_same_statement_different_evidence",
    ),
    (*FUNCTION_INPUTS, "docs/milestones/Pointwise.lath", "docs/milestones/Pointwise.lean",
     "tests/formal/OnePoint.lean"),
    binaries=("target/release/lath-preview",), executables=("lean",),
)


SET_INPUTS = tuple(dict.fromkeys((
    *FUNCTION_INPUTS, *SUITES["H02"].inputs, "tests/qualification_h02.py",
    "tests/formal_sets.py", "docs/milestones/SetMaps.lath", "docs/milestones/SetMaps.lean",
    "tests/formal/Choose.lath", "tests/formal/Outside.lean",
)))
SET_BINARIES = (*SUITES["H02"].binaries,
                ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Set/Image.olean")


FINITE_INPUTS = (*SET_INPUTS, "tests/qualification_st01.py", "tests/formal_finite.py",
                 "docs/milestones/FiniteRows.lath", "docs/milestones/FiniteRows.lean")
FINITE_BINARIES = (
    *SUITES["H02"].binaries,
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Fin/Basic.olean",
)


SUITES["FS01"] = Suite(
    "tests.qualification_fs01",
    (
        "FiniteRows.test_bounds_and_scopes",
        "FiniteRows.test_changed_evidence",
        "FiniteRows.test_editor_bounds",
        "FiniteRows.test_hidden_numeral",
        "FiniteRows.test_nested_positions",
        "FiniteRows.test_no_implicit_wrap",
        "FiniteRows.test_positions",
    ),
    (*FINITE_INPUTS, "tests/formal/WrappedColumn.lath"), binaries=FINITE_BINARIES,
    executables=("lean", "lake", "git"),
)


SUITES["FS02"] = Suite(
    "tests.qualification_fs02",
    (
        "SumLaws.test_branch_hovers",
        "SumLaws.test_changed_cases",
        "SumLaws.test_checked_identities",
        "SumLaws.test_repeated_position",
    ),
    (*FINITE_INPUTS, "docs/milestones/SumLaws.lath", "docs/milestones/SumLaws.lean",
     "tests/formal/RepeatedIndex.lean"),
    binaries=FINITE_BINARIES, executables=("lean", "lake", "git"),
)


SQUARE_INPUTS = (*FINITE_INPUTS, "docs/milestones/Squares.lath", "docs/milestones/Squares.lean")
SQUARE_BINARIES = (
    *FINITE_BINARIES,
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Group/Finset.olean",
)


SUITES["IQ02"] = Suite(
    "tests.qualification_iq02",
    (
        "Squares.test_changed_premises",
        "Squares.test_checked_characterizations",
        "Squares.test_invalid_squares",
        "Squares.test_operator_hovers",
    ),
    SQUARE_INPUTS, binaries=SQUARE_BINARIES, executables=("lean", "lake", "git"),
)


FIT_INPUTS = (*SQUARE_INPUTS, "tests/formal_fit.py", "docs/milestones/Polynomials.lath",
              "docs/milestones/Polynomials.lean", "docs/milestones/LeastSquares.lean",
              "docs/milestones/LossChange.lath", "docs/milestones/LossChange.lean",
              "docs/milestones/IndexedRows.lean")
FIT_BINARIES = (*SQUARE_BINARIES, "target/release/examples/derive_probe")


SUITES["LS01"] = Suite(
    "tests.qualification_ls01",
    (
        "LossChange.test_calculation_views",
        "LossChange.test_changed_data",
        "LossChange.test_checked_identities",
        "LossChange.test_every_list_position",
    ),
    FIT_INPUTS, binaries=FIT_BINARIES, executables=("lean", "lake", "git"),
)


SLOPE_INPUTS = (
    *FIT_INPUTS, "tests/formal_polynomials.py", "tests/qualification_w01.py",
    "docs/milestones/BestSlope.lath", "docs/milestones/BestSlope.lean",
    "docs/milestones/SampleArithmetic.lath", "docs/milestones/SampleArithmetic.lean",
    "docs/milestones/FitExamples.lath", "docs/milestones/FitExamples.lean",
)
SLOPE_BINARIES = (
    *FIT_BINARIES,
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum/Basic.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum/Pow.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum/Eq.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum/Inv.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Rat/Cast/CharZero.olean",
)


SUITES["LS02"] = Suite(
    "tests.qualification_ls02",
    (
        "BestSlope.test_arithmetic",
        "BestSlope.test_changed_hypotheses",
        "BestSlope.test_changed_samples",
        "BestSlope.test_checked_alternatives",
        "BestSlope.test_editor_premises",
        "BestSlope.test_four_samples",
    ),
    SLOPE_INPUTS, binaries=SLOPE_BINARIES, executables=("lean", "lake", "git"),
)


VECTOR_INPUTS = (
    *FINITE_INPUTS, "tests/formal_fit.py",
    "docs/milestones/Vectors.lath", "docs/milestones/Vectors.lean",
    "tests/formal/DotComparison.lean", "tests/formal/MixedDimensions.lath",
)
VECTOR_BINARIES = (
    *FINITE_BINARIES,
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Matrix/Mul.olean",
)


SUITES["VE01"] = Suite(
    "tests.qualification_ve01",
    (
        "Vectors.test_changed_coordinates",
        "Vectors.test_coordinate_laws",
        "Vectors.test_dimension_conflict",
        "Vectors.test_editor_dimensions",
        "Vectors.test_library_agreement",
    ),
    VECTOR_INPUTS, binaries=VECTOR_BINARIES, executables=("lean", "lake", "git"),
)


PROJECTION_INPUTS = tuple(dict.fromkeys((
    *SLOPE_INPUTS, *VECTOR_INPUTS, "tests/qualification_ls01.py",
    "tests/qualification_ls02.py", "tests/qualification_ve01.py",
    "docs/milestones/Projection.lath", "docs/milestones/Projection.lean",
    "docs/milestones/ProjectionArithmetic.lath", "docs/milestones/ProjectionArithmetic.lean",
    "docs/milestones/ProjectedPair.lath", "docs/milestones/ProjectedPair.lean",
    "tests/formal/ProjectionComparison.lean",
)))


SUITES["VE02"] = Suite(
    "tests.qualification_ve02",
    (
        "Projection.test_arithmetic",
        "Projection.test_changed_hypotheses",
        "Projection.test_changed_pair",
        "Projection.test_coordinates",
        "Projection.test_geometric_argument",
        "Projection.test_imported_reals",
        "Projection.test_same_gap",
    ),
    PROJECTION_INPUTS, binaries=SLOPE_BINARIES, executables=("lean", "lake", "git"),
)


MATRIX_INPUTS = (
    *VECTOR_INPUTS, "tests/qualification_ve01.py", "tests/formal_polynomials.py",
    "tests/qualification_w01.py", "docs/milestones/MatrixAction.lath",
    "docs/milestones/MatrixAction.lean", "docs/milestones/MatrixArithmetic.lath",
    "docs/milestones/MatrixArithmetic.lean", "docs/milestones/MatrixExample.lath",
    "docs/milestones/MatrixExample.lean", "tests/formal/MatrixComparison.lean",
    "tests/formal/WrongWidth.lath",
)
MATRIX_BINARIES = (
    *VECTOR_BINARIES, "target/release/examples/derive_probe",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum/Basic.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum/Eq.olean",
)


SUITES["MX01"] = Suite(
    "tests.qualification_mx01",
    (
        "Rectangular.test_arithmetic",
        "Rectangular.test_changed_orders",
        "Rectangular.test_editor_orders",
        "Rectangular.test_exchanged_sums",
        "Rectangular.test_incompatible_width",
        "Rectangular.test_library_identity",
        "Rectangular.test_rectangular_example",
    ),
    MATRIX_INPUTS, binaries=MATRIX_BINARIES, executables=("lean", "lake", "git"),
)


NORMAL_INPUTS = tuple(dict.fromkeys((
    *PROJECTION_INPUTS, *MATRIX_INPUTS, "tests/qualification_mx01.py",
    "tests/qualification_ve02.py", "docs/milestones/Criterion.lath", "docs/milestones/Criterion.lean",
    "docs/milestones/OneColumn.lath", "docs/milestones/OneColumn.lean",
    "docs/milestones/TwoSolutions.lath", "docs/milestones/TwoSolutions.lean",
    "tests/formal/NormalComparison.lean",
)))


SUITES["MX02"] = Suite(
    "tests.qualification_mx02",
    (
        "NormalSolutions.test_changed_conditions",
        "NormalSolutions.test_mathlib_and_examples",
        "NormalSolutions.test_normal_criterion",
        "NormalSolutions.test_one_column",
        "NormalSolutions.test_two_minima",
    ),
    NORMAL_INPUTS, binaries=tuple(dict.fromkeys((*SLOPE_BINARIES, *MATRIX_BINARIES))),
    executables=("lean", "lake", "git"),
)


SUITES["ST01"] = Suite(
    "tests.qualification_st01",
    (
        "SetMaps.test_changed_membership",
        "SetMaps.test_checked_terms",
        "SetMaps.test_editor_expansion",
        "SetMaps.test_outside_witness",
    ),
    SET_INPUTS, binaries=SET_BINARIES, executables=("lean", "lake", "git"),
)


SUITES["ST02"] = Suite(
    "tests.qualification_st02",
    (
        "Intersections.test_both_directions",
        "Intersections.test_distinct_witnesses",
        "Intersections.test_editor_directions",
        "Intersections.test_one_direction",
    ),
    (*SET_INPUTS, "tests/qualification_st01.py", "docs/milestones/Intersections.lath",
     "docs/milestones/Intersections.lean", "tests/formal/WrongIntersection.lath"),
    binaries=SET_BINARIES, executables=("lean", "lake", "git"),
)


ALGEBRA_INPUTS = (
    *FUNCTION_INPUTS, "tests/formal_operations.py", "docs/milestones/Operations.lath",
    "docs/milestones/Operations.lean",
)
ALGEBRA_BINARIES = (
    "target/release/lath-preview",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Group/Basic.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Group/Defs.olean",
)


SUITES["AL01"] = Suite(
    "tests.qualification_al01",
    (
        "Operations.test_chosen_operations",
        "Operations.test_law_origins",
        "Operations.test_missing_choice_and_identity",
        "Operations.test_swapped_structure",
    ),
    ALGEBRA_INPUTS, binaries=ALGEBRA_BINARIES, executables=("lean", "lake", "git"),
)


SUITES["AL02"] = Suite(
    "tests.qualification_al02",
    (
        "Calculations.test_calculations",
        "Calculations.test_display",
        "Calculations.test_missing_law",
        "Calculations.test_real_specialization",
    ),
    tuple(dict.fromkeys((
        *ALGEBRA_INPUTS, *SUITES["H02"].inputs, "tests/qualification_h02.py",
        "docs/milestones/Calculations.lath", "docs/milestones/Calculations.lean",
        "tests/formal/AlgebraCitations.lean", "tests/formal/RealSpecialization.lean",
        "docs/mathlib-sample.md",
    ))),
    binaries=tuple(dict.fromkeys((*ALGEBRA_BINARIES, *SUITES["H02"].binaries))),
    executables=("lean", "lake", "git"),
)


LOOKUP_INPUTS = tuple(dict.fromkeys((
    *ALGEBRA_INPUTS, "tests/formal_lookup.py", "docs/specification/theorem-index.md",
    "docs/milestones/Lookup.lath", "docs/milestones/Citations.lath", "docs/milestones/Citations.lean",
    "docs/mathlib-sample.md",
)))
LOOKUP_BINARIES = (
    *ALGEBRA_BINARIES, ".lake/build/lib/lean/backends/lean/Search.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Logic/Basic.olean",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Set/Basic.olean",
    ".lake/packages/mathlib/Mathlib/Logic/Basic.lean",
    ".lake/packages/mathlib/Mathlib/Data/Set/Basic.lean",
    ".lake/packages/mathlib/Mathlib/Algebra/Group/Basic.lean",
)


SUITES["ML01"] = Suite(
    "tests.qualification_ml01",
    (
        "Lookup.test_catalog",
        "Lookup.test_fresh_processes",
        "Lookup.test_limits_and_pins",
        "Lookup.test_typed_conclusions",
    ),
    LOOKUP_INPUTS, binaries=LOOKUP_BINARIES, executables=("lean", "lake", "git"),
)


SUITES["ML02"] = Suite(
    "tests.qualification_ml02",
    (
        "Citations.test_applications",
        "Citations.test_duplicate_premise",
        "Citations.test_missing_or_wrong_instance",
        "Citations.test_stale_or_invented_selection",
    ),
    (*LOOKUP_INPUTS, "tests/qualification_al02.py", "tests/qualification_ml01.py"),
    binaries=LOOKUP_BINARIES, executables=("lean", "lake", "git"),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n").encode()


def file_hash(path):
    if not path.is_file() or not path.stat().st_size:
        raise ValueError(f"Missing or empty artifact: {path}")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory(paths, *, revision=None):
    result = {}
    for name in paths:
        path = ROOT / name
        if path.resolve() != path or not path.is_relative_to(ROOT) or path == ROOT:
            raise ValueError(f"Invalid artifact path: {name}")
        if name in result:
            raise ValueError(f"Duplicate artifact: {name}")
        result[name] = file_hash(path)
        if revision is not None:
            blob = subprocess.run(
                ["git", "cat-file", "blob", f"{revision}:{name}"],
                cwd=ROOT, capture_output=True,
            )
            if blob.returncode or digest(blob.stdout) != result[name]:
                raise ValueError(f"Uncommitted or changed qualification input: {name}")
    return result


def binary_hashes(artifacts, executables):
    binaries = {"python": file_hash(Path(sys.executable)), **inventory(artifacts)}
    for command in executables:
        path = shutil.which(command)
        if not path:
            raise ValueError(f"Missing executable: {command}")
        binaries[command] = file_hash(Path(path).resolve())
    return binaries


def source_snapshot(inputs, binaries=(), executables=()):
    """Bind reviewed inputs and tools to the current committed revision."""
    revision = subprocess.check_output(
        ["git", "rev-parse", "--verify", "HEAD^{commit}"], cwd=ROOT, text=True
    ).strip()
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("Invalid source revision")
    return {
        "baseCommit": revision,
        "environment": {"platform": platform.platform(), "python": sys.version},
        "inputs": inventory(("tools/qualify.py", *inputs), revision=revision),
        "binaries": binary_hashes(binaries, executables),
        "policy": inventory(POLICY, revision=revision),
    }


def manifest(task):
    if task not in SUITES:
        raise ValueError(f"Unknown or unimplemented suite: {task}")
    suite = SUITES[task]
    if not suite.cases or len(set(suite.cases)) != len(suite.cases):
        raise ValueError("Empty or duplicate case selection")
    return {
        "suite": task,
        "command": ["python3", "tools/qualify.py", "run", task],
        "cases": [f"{suite.module}.{case}" for case in suite.cases],
        **source_snapshot(
            (suite.module.replace(".", "/") + ".py", *suite.inputs),
            suite.binaries, suite.executables,
        ),
    }


class Results(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.passed = []

    def addSuccess(self, test):
        super().addSuccess(test)
        self.passed.append(test.id())


def discovered(tests):
    """Inspect nested unittest suites without starting their fixtures."""
    for case in tests:
        if isinstance(case, unittest.TestSuite):
            yield from discovered(case)
        else:
            yield case.id()


def execute(tests, expected):
    """An ordinary unittest OK can include skipped and expected failures."""
    if not expected or tests.countTestCases() != len(expected):
        raise ValueError("Empty or incomplete test selection")
    selected = list(discovered(tests))
    if selected != expected:
        first = next((i for i, pair in enumerate(zip(selected, expected)) if pair[0] != pair[1]),
                     min(len(selected), len(expected)))
        raise ValueError(f"Missing, duplicate or unexpected test at position {first + 1} ("
                         f"expected {expected[first:first + 1]}, discovered {selected[first:first + 1]})")
    runner = unittest.TextTestRunner(verbosity=2, resultclass=Results)
    with redirect_stdout(sys.stderr):
        outcome = runner.run(tests)
    if not outcome.wasSuccessful() or outcome.shouldStop:
        raise ValueError("Failing or interrupted suite")
    if outcome.skipped or outcome.expectedFailures:
        raise ValueError("Skipped or expected failure in required suite")
    if outcome.testsRun != len(expected) or outcome.passed != expected:
        raise ValueError("Missing, duplicate or unexpected result")
    return [{"case": case, "status": "passed"} for case in outcome.passed]


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="microseconds")


def report(snapshot, start, end, results):
    return {
        "version": 1,
        "manifest": snapshot,
        "started": start,
        "finished": end,
        "results": results,
        "resultsSha256": digest(encode(results)),
        "verdict": "passed",
    }


def verify(data, task, sha256):
    """Check a complete successful report against an external pin and live inputs."""
    if digest(data) != sha256:
        raise ValueError("Report digest mismatch")
    snapshot = manifest(task)
    value = json.loads(data)
    if not isinstance(value, dict) or value.get("manifest") != snapshot:
        raise ValueError("Stale or mismatched manifest")
    times = []
    for field in ("started", "finished"):
        raw = value.get(field)
        if not isinstance(raw, str) or not raw.endswith("+00:00"):
            raise ValueError("Expected a UTC timestamp")
        dt = datetime.fromisoformat(raw)
        if dt.isoformat(timespec="microseconds") != raw:
            raise ValueError("Invalid timestamp")
        times.append(raw)
    if times[1] < times[0]:
        raise ValueError("Reversed timestamps")
    expected = [{"case": case, "status": "passed"} for case in snapshot["cases"]]
    # Exact canonical bytes reject duplicate keys, bool/int confusion, unknown
    # fields, partial outcomes and a self-consistently rehashed failure.
    if encode(report(snapshot, *times, expected)) != data:
        raise ValueError("Invalid or incomplete qualification evidence")


def run(task):
    snapshot = manifest(task)
    started = timestamp()
    loader = unittest.TestLoader()
    name = SUITES[task].module
    module = importlib.import_module(name)
    if Path(module.__file__).resolve() != ROOT / (name.replace(".", "/") + ".py"):
        raise ValueError("Unexpected test module location")
    tests = loader.loadTestsFromModule(module)
    if loader.errors:
        raise ValueError("\n".join(loader.errors))
    results = execute(tests, snapshot["cases"])
    data = encode(report(snapshot, started, timestamp(), results))
    verify(data, task, digest(data))
    return data


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("run").add_argument("suite")
    commands.add_parser("check", help="run and check the E01 public control")
    check = commands.add_parser("verify", help="compare saved evidence against a trusted digest")
    check.add_argument("suite")
    check.add_argument("file", type=Path)
    check.add_argument("sha256")
    args = parser.parse_args(argv)
    try:
        if args.command == "verify":
            verify(args.file.read_bytes(), args.suite, args.sha256)
            print(f"Validated {args.suite} evidence {args.sha256}")
        else:
            # Do not execute stale bytecode even on a timestamp/size collision.
            with tempfile.TemporaryDirectory() as cache:
                sys.pycache_prefix = cache
                data = run("E01" if args.command == "check" else args.suite)
            print(f"Report SHA-256 {digest(data)}", file=sys.stderr)
            sys.stdout.buffer.write(data)
    except (ImportError, OSError, ValueError, RecursionError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
