# 公式の展開の順序の性質と順序型

調べた日は 2026-12-14 である。記号は [01-plan.md](01-plan.md) と [02-totality.md](02-totality.md) に従う。

## 1. 主張

$`s`$ を標準形の列（`Legal`）とし、$`s[n]`$ を公式の展開とする。全域性（[02-totality.md](02-totality.md) §5）により $`s[n]`$ はいつも定まる。

| 主張 | Lean |
|---|---|
| $`s \ne ()`$ なら $`s[n] \lt_{\mathrm{lex}} s`$ | `WyPto.Total.expand_lex_lt` |
| $`i \le j`$ なら $`s[i]`$ は $`s[j]`$ の prefix | `WyPto.Total.expand_prefix` |
| $`s[0]`$ は $`s`$ から末尾を除いた列。$`()[n] = ()`$ | `expand_zero`、`expand_nil` |
| $`m \ge 1`$ なら $`(1, m+1)[1] = (1, m)`$ | `expand_seed_one` |
| 写しがあるとき、$`s[n]`$ は $`(s_0, \ldots, s_{x_0 - 1}, s_{x_0} - 1)`$ で始まる | `expand_decrement` |

ここで $`x_0 = |s| - 1`$ である。写しがあるとは、展開の山 $`R`$ の列の数が $`x_0`$ より多いことをいう。写しがないとき $`s[n] = (s_0, \ldots, s_{x_0 - 1})`$ である（`values_of_short`）。

どれも標準の公理（`propext`、`Classical.choice`、`Quot.sound`）だけに依る。数値でも確かめた（長さ 2〜6 の標準形の展開 10312 個で反例 0）。

## 2. 最初の変化の証明

$`M = M(s)`$ を $`s`$ の山、$`t`$ を列 $`x_0`$ の一番上の節点、$`r`$ を $`t`$ の親、$`c_r`$ を $`r`$ の列とする。$`t`$ は列 $`x_0`$ の $`T`$ 段目、$`r`$ は列 $`c_r`$ の $`j`$ 段目にあるとする。

写しがあるとき、$`R`$ の列 $`x_0`$ は 0 番目の写しで、次の二つの部分からなる。

- 下の部分（$`1, \ldots, T-1`$ 段目）：$`M`$ の列 $`x_0`$ の $`t`$ より下の節点と、行も左の参照も同じ（wy-wo-por の `block0_cells`）。
- 上の部分（$`T, T+1, \ldots`$ 段目）：列 $`c_r`$ の、公式の行が $`t`$ の公式の行以上の節点の写し。標準形の山では、親は $`t`$ より行の低い節点のうち一番上のものなので（`canonical_rawParent_highest_below`）、これはちょうど $`r`$ より上の節点 $`j+1, j+2, \ldots`$ 段目である（`filter_eq_drop`）。写しの左の参照は元と同じ（`below_eq_left`）。

値の規則は、各列で

```math
v(k) = v(k+1) + v(\mathrm{left}(k+1)), \qquad v(\text{一番上}) = 1
```

である。値は上から決まるので、上の鎖の左の参照が同じ二つの節点は値が同じになる（`value_transport`）。

1. $`R`$ の列 $`x_0`$ の $`T-1`$ 段目と、列 $`c_r`$ の $`j`$ 段目（$`r`$）は、上の鎖が同じである。よって $`v_R(x_0, T-1) = v(r)`$。
2. $`M`$ では $`t`$ の左の参照が $`r`$ なので、$`v_M(x_0, T-1) = 1 + v(r)`$。
3. $`1, \ldots, T-1`$ 段目の左の参照は $`R`$ と $`M`$ で同じで、参照先の列（$`x_0`$ より左）も同じである。差 1 は下まで保たれる：$`v_R(x_0, 1) + 1 = v_M(x_0, 1) = s_{x_0}`$。

列 $`x_0`$ より左は $`R`$ と $`M`$ で同じなので（`values_prefix`）、主張が出る（`block0_value`、`expand_decrement`）。

## 3. prefix の証明

写しがある展開では、列 $`X \ge x_0`$ は $`X = x + w \cdot i`$（$`w = x_0 - c_r`$、$`x`$ は $`i`$ 番目の写しの列）と一意に書ける（`block_unique`）。$`R`$ の列 $`X`$ は、$`M`$、$`R`$ の列 $`0, \ldots, X-1`$、$`x`$、$`i`$ だけから `copyColumn` で決まる（wy-wo-por の `ColumnsInv`）。写しの数 $`n`$ には依らない。

$`i \le j`$ のとき、$`R_i`$ の長さは $`R_j`$ の長さ以下である。$`X`$ についての帰納法で、$`X \lt |R_i|`$ なら $`R_i`$ と $`R_j`$ の列 $`X`$ は同じになる（`diagram_prefix`）。$`R_i`$ に写しがないときは $`s[i] = (s_0, \ldots, s_{x_0 - 1})`$ で、$`s[j]`$ はこれで始まる（§2）。

## 4. 順序型

WO-PTO-Lean の `LegalDynamics`、`GeneratedWellOrder`、`OmegaPTO/Native` を、公式の展開に置き換えて写した（`WyPto/Total/Dynamics.lean`、[NOTICE](../NOTICE)）。使う展開の性質は §1 の表と、展開関係の整礎性（wy-wo-por の `FinalStageF.wellFounded_step`）だけである。

- 種 $`S_D = (1, D+2)`$ から展開で届く列を「生成された列」とする。
- 生成された列の上で、$`\lt_{\mathrm{lex}}`$ は展開関係の推移閉包と一致し（`generated_order_iff`）、整列順序である（`generated_order`）。
- その順序型を $`\mathrm{otp}(\omega\text{-Y}_{\mathrm{official}})`$（`WyPto.Dyn.omegaType`）、$`s`$ の位置を $`\rho(s)`$ とする。$`a(D) = \rho(S_D)`$ である（`WyPto.Dyn.b`）。

新しく示したのは、位置と展開関係の順位が同じことである（`rho_eq_officialRank`）。

```math
\rho(s) = \mathrm{rank}(s) \quad (s \text{ は生成された列}), \qquad a(D) = \mathrm{rank}(S_D).
```

証明は展開関係の整礎性による帰納法で、両辺が同じ漸化式 $`\sup_n \bigl(\cdot(s[n]) + 1\bigr)`$ を満たすことによる（左辺は `first_cofinal`、右辺は `Acc.rank_eq`）。

これと上界 [01-plan.md](01-plan.md) §4.2 を合わせて：

```math
\mathrm{otp}(\omega\text{-Y}_{\mathrm{official}}) = \sup_n \mathrm{rank}((1, n)) \le \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}}) = |\mathrm{ACA}_0 + \textstyle\bigcup_K T_K|_{\mathrm{WO}}
```

（`omegaType_eq_officialRank`、`omegaType_le_weak`）。種ごとには $`a(D) \le \mu(\mathrm{dimOf}(S_D) + 1, 1) \le b(\mathrm{dimOf}(S_D) + 2)`$ である。

## 5. ファイル

| ファイル | 内容 |
|---|---|
| `WyPto/Total/Decrement.lean` | 値の移し（`value_transport`）、0 番目の写しの一番下の値（`block0_value`）、最初の変化（`expand_decrement`） |
| `WyPto/Total/Prefix.lean` | 写しの分解の一意性、山の prefix（`diagram_prefix`）、`expand_prefix`、`expand_lex_lt`、`expand_zero`、`expand_nil`、`expand_seed_one` |
| `WyPto/Total/Dynamics.lean` | 生成された列の整列順序、$`\rho = \mathrm{rank}`$、順序型の上界、標準形の閉包（`Generated.take`、`Generated.lower`、[04-lower.md](04-lower.md) §2） |

## 6. 次

- 下界 $`b(D) \le a(D)`$（[01-plan.md](01-plan.md) §3、[04-lower.md](04-lower.md)）。
