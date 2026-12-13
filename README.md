# lath
A declarative mathematical language designed to express formal proofs as naturally as mathematicians write them, with bidirectional interoperability with Lean.

## 最初の二つの証明

[受入テストの実測結果と修正記録](docs/validation.md)

実数の不等式をつなぐ [strict_bound](examples/strict_bound.lath) と、任意の実数より大きい実数の存在を示す [larger](examples/larger.lath) を扱う試作版です。各例に独立した Lean 原稿も用意しています。[最小言語仕様案](docs/spec.md) に紙の数学との対応、文法、検証の範囲をまとめました。

```text
theorem strict_bound
  let a, b, c ∈ ℝ
  assume hab : a ≤ b
  assume hbc : b < c
  show a < c
proof
  calc
    a ≤ b  by hab
      < c  by hbc
end
```

### 実行

Linux、Python 3.11 以降の標準ライブラリ、Lean 4.19.0 と付属の Lake を使います。リポジトリのルートで実行してください。変換、文脈の照会、単体テストは Python だけで動きます。

```sh
python3 -m lath to-lean examples/strict_bound.lath
python3 -m lath from-lean examples/larger.lean
python3 -m lath inspect examples/strict_bound.lath strict_bound s1
python3 -m lath search examples/larger.lath larger s1
python3 -m unittest -v
```

検証には `lean-toolchain` のバージョンと `lake-manifest.json` に固定した Mathlib が必要です。初回は GitHub に接続します。Mathlib のキャッシュを利用できる環境では、ビルド前に `lake exe cache get Mathlib.Data.Real.Basic` で所要時間を短縮できます。

```sh
lake build Mathlib.Data.Real.Basic
python3 -m lath verify examples/strict_bound.lath
python3 -m lath roundtrip examples/strict_bound.lath
python3 -m lath roundtrip examples/larger.lean
python3 -m unittest -v tests.lean_integration
```

`verify` と `roundtrip` は拡張子 `.lean` の入力を Lean として扱います。変換は対象の構文だけを読み、未対応の行があればエラーを返します。変換だけでは正しさを判定しません。Lean の任意のプログラム、定義、自由なタクティック列には対応していません。

### 一段だけを直す

次の操作は作業用コピーの 8 行目を誤った `a < b  by hab` に変え、検証後に元の一段を復元します。段の識別子は宣言内の順番で `s1`、`s2` と数えます。`by ?first` という穴を置いた場合は `'?first'` でも指定できます。

```sh
draft=$(mktemp)
sed '8s/≤/</' examples/strict_bound.lath > "$draft"
python3 -m lath inspect "$draft" strict_bound s1
rev=$(python3 -m lath inspect "$draft" strict_bound s1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["revision"])')
python3 -m lath try "$draft" strict_bound s1 'a ≤ b  by hab' --revision "$rev"
python3 -m lath apply "$draft" strict_bound s1 'a ≤ b  by hab' --revision "$rev"
python3 -m lath verify "$draft" --against examples/strict_bound.lath
cmp "$draft" examples/strict_bound.lath
```

- `inspect` は目標、変数、仮定、証人、未解決箇所、診断を JSON で返します。`search` は型が一致する仮定、`lt_add_one`、引数を同名で渡せる先行宣言を探します。候補には `verified: false` が付きます。
- `try` は書き込まずに変更前後を検証します。`apply` はファイル全体の SHA-256 が指定した版と一致し、修正後の全宣言が検証済みになったときだけ書き込みます。行末コメントと改行は保持します。複数の穴を残しながら作業するときは原稿を直接編集できます。
- `verify --against 元の原稿` は同じ言語の二つの原稿を照合します。単独の `verify` は入力時点の主張を基準にするため、過去のすり替えを検出するには元の原稿を別途保存してください。
- `verified` が最終判定です。`statementPreserved`、`obligations`、`lean.status`、`lean.axioms`、`lean.unapproved` を分けて確認できます。どちらかの公理一覧が取れなければ `axiomDelta` は `null` です。`roundtrip` は主張・証明構造・字面・公理の保存を個別に報告します。

終了コードは成功が 0、検証不成立が 1、構文・入出力エラーや版の競合が 2 です。入力エラーは標準エラーに出力します。照会の成功は証明の成功を意味しません。
