# 初回の受入テスト結果

2026-12-13、Linux x86_64 で実行。Python 3.12.14、Lean 4.19.0（`6caaee842e94`）、Lake 5.0.0、Mathlib v4.19.0（`c44e0c8ee63ca166450922a373c7409c5d26b00b`）を使用した。Python 側の処理は標準ライブラリのみを使う。

## 再現手順と実測

リポジトリのルートで次を実行する。今回は Mathlib の配布キャッシュに接続できなかったため、必要なモジュールをソースからビルドした。

```sh
lake build Mathlib.Data.Real.Basic
python3 -m unittest -v
python3 -m unittest -v tests.lean_integration
python3 -m lath verify examples/strict_bound.lath
python3 -m lath verify examples/larger.lath
```

単体テスト **23/23**、Lean 統合テスト **5/5** が成功。スキップはない。単体テストでは検証器の不在、未知の公理、編集競合を模擬した。統合テストは実際の Lean を起動した。生成した宣言に対し、各定理を明示的な全称量化と含意で書き直した型の証明としても Lean に検査させた。

| 受入条件 | 実測した結果 |
| --- | --- |
| 正しい原稿 | `strict_bound` と `larger` ともに `verified: true`。未解決箇所は 0。どちらも `Classical.choice`、`Quot.sound`、`propext` に依存し、許容範囲外の公理は 0。 |
| 一段目の誤り | 8 行目の `hab` の型の不一致を検出。修正後、元の原稿とバイト単位で一致した。 |
| 仮定のすり替え | `hab` と一段目をともに `a < b` にすると Lean は受理した。`--against` と同じ比較処理で `statementPreserved: false`、`verified: false` になった。 |
| 弱い仮定 | `hbc` と二段目を `b ≤ c` にすると連鎖は `a ≤ c` で止まり、`proof.conclusion_mismatch`。別途 Lean で `a = b = c = 0` による反証に成功。 |
| 未完成の原稿 | `?first` の目標と仮定を照会できた。依存する補題に穴、`sorry`、`admit` を置くとすべて不合格。補題を完成させた原稿は Lean が受理した。 |
| 往復 | 2 例 × 2 方向の 4 通りすべてで変換前後を Lean で検証。主張、証明構造、使用公理が一致した。見本は正規形なので字面も一致した。未対応の Lean の定義・公理・コメント・タクティックを付けた入力は変換エラーになった。 |
| 量化の順序 | `∀ x, ∃ y` では証人 `x + 1` で成功。`∃ y, ∀ x` に入れ替えて先に `x + 1` を選ぶと `scope.witness`。任意の候補 `y` に対して `x = y` とする反証も Lean で成功。 |

二つの反証は [Counterexamples.lean](../tests/Counterexamples.lean) に手で記述した。`verify` による反例の自動発見は実装していない。

## 一段の修正記録

[README の修正手順](../README.md#一段だけを直す) を実行した。`inspect` が返した `diagnostics[0]` は次のとおり。

```json
{
  "revision": "35c482441f83483f84f72b8b88c0ab8679550a7a0e895b23c1236b75d8b5c9a2",
  "declaration": "strict_bound",
  "source": {"line": 8, "text": "a < b  by hab", "reasonColumn": 15},
  "message": "This step needs a < b. The reason hab proves a ≤ b.",
  "code": "proof.reason_type_mismatch",
  "expected": "a < b",
  "actual": {"reference": "hab", "type": "a ≤ b"},
  "step": "s1",
  "suggestion": {"replaceStepWith": "a ≤ b  by hab", "verified": false}
}
```

1. この版と候補を `try` に渡すと `verified: true`、`applied: false` となり、ファイルには誤った一段が残った。
2. 同じ入力の `apply` は再検証を行い、`verified: true`、`applied: true` を返した。修正後の版は `69c4b8ed2242b0fa0f7cffef9fd3b6207e58b7a9fe516a8b376f895895cdc89d`。
3. 正しい見本を基準に `verify --against` で照合し、主張の一致と公理の増減がないことを確認した。修正前の誤った版は Lean の実行前に止まるため、その版との公理差分は未確認を表す `null` である。

これらは開発用の二例に対する機能テストである。[比較評価の計画](spec.md#5-比較評価の計画) にある同一予算でのモデル比較、未使用問題での成績、読者による評価は未実施。
