.PHONY: check test lean pilot completion mathlib

check: test lean pilot completion

test:
	python3 -m unittest discover -v

lean: mathlib
	python3 -m unittest -v tests.lean_integration tests.lean_reasons tests.lean_semantic
	python3 -m tests.test_algebra --lean
	python3 -m tests.test_normalize --lean
	python3 -m tests.test_completion_lean --lean

pilot: mathlib
	python3 -m benchmarks benchmarks/pilot.json

completion: mathlib
	python3 -m benchmarks.completion

mathlib:
	lake build Mathlib.Data.Real.Basic

.PHONY: backend worker-test rust-test migration check-development check-all measure

backend:
	lake build Mathlib.Data.Real.Basic LathBackend

worker-test: backend
	python3 -m unittest -v tests.lean_worker

rust-test:
	cargo fmt --all -- --check
	cargo clippy --locked --all-targets -- -D warnings
	cargo test --locked
	cargo build --release --locked
	python3 -m unittest -v tests.rust_differential

migration: worker-test rust-test
	python3 -m unittest -v tests.rust_lean

check-development: test lean migration
	python3 -m unittest -v tools.test_roadmap
	python3 tools/roadmap.py --development
	@echo 'Development checks passed. Release approval is separate.'

check-all: check migration

measure: backend rust-test
	python3 -m benchmarks.syntax --repeats 7
	python3 -m benchmarks.worker --repeats 3

.PHONY: distribution install

distribution:
	python3 tools/install.py --build-only

install:
	python3 tools/install.py --prefix "$$PREFIX"
