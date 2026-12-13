# upper.md の形式化の計画

**状態.** M0 (言語・理論・順序数の定義と目標の定理の記述) と、M1 のうち (E2)、順序型の比較、自由な枠での (E1) が済んだ。進捗は [task.md](task.md) にある。Lean のコードは [lean/](../lean/) にある。残りは計画である。[upper.md](../upper.md) の上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ を Lean で証明する計画を書く。証明論的順序数は Goucher と hzyhhzy と同じ定義を使う。

## 0. 要約

- 目標は 1 節の命題 `UpperBound` を証明することである。$`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ は、Goucher の $`|Z_2|`$ の定義を三階の言語に広げて定める。
- 証明は Goucher と同じく完全性定理を通す。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで、ある再帰的な順序 $`P`$ の最小元原理が成り立つことを示す。$`P`$ の順序型は $`|\text{1-Y}|+1`$ 以上にとる。
- upper.md の概略を、形式化しやすい形に三か所組み替える。

| 部分 | upper.md | この計画 |
|---|---|---|
| 意味の層 | $`L_{\omega_1}`$ 上の真理の塔、Skolem 閉包、Mostowski 崩壊 | 順序数の上の関係 $`R`$ ([1y-wo-por](https://github.com/koteitan/1y-wo-por) の patterns of resemblance による意味の層) |
| 補題 A | 組合せの層をモデルの内部で証明し直す | 証書 (Goucher の方法)。モデルの内部では検査器の健全性だけを示す |
| 供給文 | 列 $`(\alpha_n)`$ と塔の符号 | ラベルの構造 $`(\alpha, \prec, R, c)`$ の存在だけを述べる文 |

- 規模の見積りは 6〜12 万行である (3 節)。比較として、Goucher の z2_eq_bm4 は 46,027 行である。

## 1. 目標の定理

Goucher の論理ライブラリ ([z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)) は多ソートの一階論理である。強完全性定理は、署名の記号の符号化 (`SymbolCoding`) を受け取る一般的な形で証明されている ([NativeCompleteness.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/NativeCompleteness.lean))。二階算術の署名 `sig` (ソートは数と集合) の横に、三階の署名を足す。

| 名前 | 内容 |
|---|---|
| `sig₃` | ソートは数・集合・クラスの 3 つ。関数は $`0, S, +, \cdot`$。関係は「数 $`\in`$ 集合」と「集合 $`\in`$ クラス」の 2 つ |
| `theory₃ k` | [lower.md の 1.4 節](../lower.md#14-理論と証明論的順序数) の $`\Pi^2_k\text{-}\mathsf{CA}_0`$ の公理 |
| `Presentation₃ k` | Goucher の `Presentation` の欄 (算術的な比較論理式、再帰性、推移性、比較可能性) と、`theory₃ k` での最小元原理の Hilbert 導出 |
| `pto₃ k` | `Presentation₃ k` 全体にわたる順序型の上限。これが $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ である |
| `oneYType wo` | 生成された 1-Y 数列全体 `GeneratedExpr` の辞書式順序 `GeneratedLt` の順序型。定義は 1y-wo-por の [OneY/Dynamics.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/Dynamics.lean) (Phyrion の定義) |

`Presentation₃` は hzyhhzy の `FragmentPresentation` ([Fragment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Fragment.lean)) と同じ形である。ただし $`Z_2`$ の導出の欄は持たない。比較論理式は `sig₃` の算術的な論理式 (数の量化子と数の等号だけを使うもの) として直接とるので、`sig` の論理式を写す翻訳は要らない。最小元原理の文は z2_eq_bm4 の `minimumSentence` を「数 $`\in`$ 集合」の関係について使う。

```lean
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1
```

`wo` は 1y-wo-por の `generated_strictWellOrder expansion_wellFounded` で与えられる。これは Goucher の `bm4Type wo` と同じ形である。

Lean のファイルは次のとおりである (計 740 行)。どれも `sorry` を含まず、公理は `propext`、`Classical.choice`、`Quot.sound` だけである。

| ファイル | 内容 |
|---|---|
| [Theory3.lean](../lean/OneYBounds/Theory3.lean) | `sig₃`、$`\Pi^2_k`$ 論理式 `Pi2`、`theory₃ k`、標準モデル `fullModel₃` で公理が成り立つこと (`fullModel₃_models`)、完全性定理の適用 `derive₃` |
| [Ordinal3.lean](../lean/OneYBounds/Ordinal3.lean) | `Presentation₃ k`、健全性による整礎性、`pto₃ k`、`pto₃` の単調性 |
| [Statement.lean](../lean/OneYBounds/Statement.lean) | `oneYType`、`UpperBound`、最後の段の補題 `oneYType_lt_pto₃_of_lt_type` |
| [Rank.lean](../lean/OneYBounds/Rank.lean) | (E2) `Gen.exists_le_expand`、順序型の比較 `oneYType_lt_type` |
| [Free.lean](../lean/OneYBounds/Free.lean) | 自由な枠 (`Term`、`Fact`、`Derives`)、その有限反映 `finiteReflection`、自由な枠での (E1) `step` |

## 2. 証明の形

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

### 2.1 順序 P

$`T`$ を次の有限列 $`\sigma`$ 全体の木とする。

```math
\sigma = \bigl(m, (N_1, d_1), \ldots, (N_j, d_j)\bigr), \qquad s_0 = \mathrm{seed}(m),\quad s_i = s_{i-1}[N_i] .
```

ここで $`s_{i-1}`$ は空でなく、$`d_i`$ は段 $`(s_{i-1}, N_i)`$ の証書 (2.3 節) として検査器に受理されるものである。$`P`$ は、$`T`$ の Kleene–Brouwer 順序 $`\lt_{\mathrm{KB}}`$ を、$`T`$ の符号の数え上げで $`\mathbb N`$ 全体に移したものである。根 (空列) が最大元になる。

外側 (Lean の型理論) で次を示す。

- (E1) どの段にも受理される証書がある (2.3 節)。自由な枠での形は証明済みである (`Free.step`)。出発点の列が生成された列であるという仮定は要らない。
- (E2) $`G`$ で $`t \lt_{\mathrm{lex}} s`$ なら、ある $`N`$ で $`t \le_{\mathrm{lex}} s[N]`$ である。これは 1y-wo-por の `generated_exprLt_iff` ($`G`$ の上で $`\lt_{\mathrm{lex}}`$ と展開による到達が一致する) から従う。よって $`T`$ の根の階数は $`|\text{1-Y}|`$ 以上である。 Lean で証明済みである (`Gen.exists_le_expand`)。
- (E3) $`P`$ では子の節点が親の節点より小さい (Kleene–Brouwer 順序の定義から)。どの節点の下にも展開ごとの子の節点がある整列順序の順序型は $`|\text{1-Y}|`$ より大きい (`oneYType_lt_type`、証明済み)。よって $`\mathrm{otp}(P) \gt |\text{1-Y}|`$ である。木の階数と Kleene–Brouwer 順序の順序型の一般的な比較は要らない。
- (E4) $`P`$ は算術的な論理式で表され、再帰的で、$`\mathbb N`$ 上の線形順序である。

### 2.2 供給文 S

$`\mathsf S`$ は次の主張である。

> 集合 $`\alpha \subseteq \mathbb N`$、関係 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、列 $`c : \mathbb N \to \alpha`$ が存在して、次を満たす。
>
> - (S1) $`\prec`$ は $`\alpha`$ の整列順序である。
> - (S2) $`R(k,\eta,a,b)`$ なら $`a \prec b`$ である。$`\eta' \prec \eta`$ かつ $`R(k,\eta,p,q)`$ なら $`R(k,\eta',p,q)`$ である。
> - (S3) 有限反映 `FiniteReflection` が、モデルの中のすべての有限図式について成り立つ。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$ であり、すべての $`k`$ と $`r \le p \lt q`$ について $`R(k, c_r, c_p, c_q)`$ である。

(S1) は $`\Pi^1_1`$ で、残りは算術的なので、$`\mathsf S`$ は $`\Sigma^1_2`$ 文である。(S1)–(S4) は、組合せの層の入口の定理が要求する 6 つの仮定 (1y-wo-por の [notes/01-design.md](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) の 2.3 節) を、可算な構造について述べたものである。ZFC では、1y-wo-por の $`R`$ と鎖 $`c`$ を $`\rho = \sup_t c_t`$ 未満に制限したものが $`\mathsf S`$ を満たす。

### 2.3 補題 A' (証書): $`\mathsf{ACA}_0 + \mathsf S`$ のすべてのモデルで $`\mathrm{WO}(P)`$ が成り立つ

**証書.** 1 段の補題 `expand_lastRepresentation_lower` (1y-wo-por の [OneY/RootIndexed/ExpansionWellFounded.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/RootIndexed/ExpansionWellFounded.lean)) は、ラベルの型 $`\alpha`$ について一般的である。使う仮定は、推移性、$`R \Rightarrow \prec`$、弱化、有限反映の 4 つだけで、整礎性は使わない。証書の規則を次の 5 つとする。

1. 推移性
2. $`R(k,\eta,a,b)`$ から $`a \prec b`$
3. 弱化
4. 有限反映の 1 回の適用 (新しいラベルの記号を導入する)
5. 仮定 (出発する図式の辺)

この規則で生成した記号の構造 (自由な枠) は 4 つの仮定を満たす。そこに 1 段の補題を適用すると、標準的な $`s`$ と $`N`$ ごとに、$`s[N]`$ の図式の表現と、末尾のラベルが小さくなることの導出が得られる。その導出を符号化したものが証書である。Goucher は BM4 の展開定理を自由な枠に適用して証書を作った。これと同じ方法である。

**内側.** $`\mathsf{ACA}_0 + \mathsf S`$ のモデルの中で次を示す。

1. 検査器の健全性。受理された証書は、出発する図式の表現から、$`s[N]`$ の図式の表現で末尾のラベルが小さいものを作る。証明は証書の長さについての算術的な帰納法による。証書の長さは非標準でもよい。
2. $`T`$ は整礎である。無限の道があれば、(S4) の鎖で根の表現を作り、1 を繰り返すと末尾のラベルの $`\prec`$-下降列が得られ、(S1) に反する。
3. $`\mathsf{ACA}_0`$ は「整礎な木の Kleene–Brouwer 順序は整列順序である」を証明する (Simpson, *Subsystems of Second Order Arithmetic*, Lemma V.1.3)。

1-Y の組合せの層 (約 29,000 行) をモデルの内部で証明し直す必要はない。モデルの内部で使う 1-Y の性質は、展開と図式を計算する算術的な関数だけである。

### 2.4 補題 C': $`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで $`\mathsf S`$ が成り立つ

1y-wo-por の意味の層 (Por/、約 800 行) をモデルの内部で行う。

1. **R.** 可算順序数 (WO 符号) の上の $`R`$ を、$`(b,k,\eta)`$ についての再帰で定める ($`\mathsf{ATR}_0`$)。各段は可算構造の上の $`\Sigma_1`$ 真理なので算術的である。(S2) は 1y-wo-por の設計ノートの 4.3 節と 4.4 節、(S3) は 4.5 節の議論を、内部の論理式で行う。
2. **上端.** 1y-wo-por は上端を $`\omega_1`$ とし、閉包点 $`\mathrm{next}(\gamma)`$ を作るところで可算個の証人を選ぶ (選択公理と $`\omega_1`$ の正則性)。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ はこれを証明しない。Feferman–Lévy のモデルでは $`\omega_1`$ の共終数が $`\omega`$ だが、その $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ は内包公理をすべて満たすからである。そこで upper.md の 4 節と同じく、上端を $`\kappa = \omega_1^L`$ にとり、証人の符号を $`\lt_L`$-最小のものにする。
3. **上端の述語.** $`\mathrm{Top}_j(\xi,x) :\iff R(j,\xi,x,\kappa)`$ を、$`(k,\eta) \in \omega \times \kappa`$ についての長さ $`\omega \cdot \kappa`$ の再帰で作る。各段はクラス構造の上の $`\Sigma_1`$ 真理なので、型 2 の量化子を含まない ($`\Pi^2_0`$ の作用素)。場合 $`\mathsf H`$ ($`\kappa = \omega_1`$) では第三階の超限再帰 (upper.md の補題 B) を使う。場合 $`\lnot\mathsf H`$ ($`\kappa`$ が可算) では $`\mathsf{ATR}_0`$ で足りる。
4. **鎖.** $`c_0 = \lambda(0)`$, $`c_{t+1} = \lambda(c_t)`$ とする (1y-wo-por の設計ノートの 3.6 節)。$`c_t \lt \kappa`$ は、場合 $`\mathsf H`$ では証人の符号の列が一つの実数になることから従う。場合 $`\lnot\mathsf H`$ では $`L`$ の中で $`\kappa`$ が正則であることから従う。
5. **(S4).** 設計ノートの 4.8 節 (上端の述語の絶対性) と 4.9 節を内部で行う。$`\alpha`$ と $`\prec`$ は $`\rho = \sup_t c_t`$ の WO 符号からとる。

### 2.5 結合

$`M`$ を `theory₃ 1` のモデルとする。

1. $`M`$ は $`\mathsf{ACA}_0`$ の公理 (算術的な本体の集合の内包公理と帰納法) を満たし、2.4 節により $`\mathsf S`$ も満たす。2.3 節の補題 A' は、これらを満たす `sig₃` の構造について述べる。クラスは使わない。
2. 2.3 節により、$`M`$ で $`\mathrm{WO}(P)`$ が成り立つ。
3. 完全性定理 (`derive₃`) から `theory₃ 1` での導出が得られ、`Presentation₃ 1` の元ができる。
4. (E3) によってその順序型は $`|\text{1-Y}|`$ より大きい。`oneYType_lt_pto₃_of_lt_type` で目標の命題が従う。

## 3. 段階

| 段 | 内容 | 見積り (行) | 使える資産 |
|---|---|---|---|
| M0 (済) | `sig₃`、`theory₃`、`Presentation₃`、`pto₃`、標準モデル $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ での健全性、完全性定理の適用、目標の命題の記述 | 464 (実績) | Goucher の論理ライブラリ |
| M1 (一部済) | 外側: 自由な枠と証書の存在 (E1)、(E2)、(E3)、$`P`$ の算術化と再帰性 (E4)。(E2)、(E3) の順序型の比較、自由な枠での (E1) は済んだ (288 行) | 5,000–15,000 | 1y-wo-por の組合せの層、Goucher と hzyhhzy の算術化の道具 |
| M2 | 補題 A' の内側: 検査器の健全性、$`T`$ の整礎性、Kleene–Brouwer 順序 | 10,000–20,000 | Goucher の検査器の健全性の証明 (同じ形) |
| M3 | モデルの内部の二階算術: WO 符号と比較、$`\mathsf{ATR}_0`$、可算構造の $`\Sigma_1`$ 充足、$`R`$ と (S2)、(S3) | 15,000–30,000 | hzyhhzy の内部モデルの道具 (一部) |
| M4 | モデルの内部の $`L`$: 構成可能階層、$`\lt_L`$、構成可能性の定義、場合 $`\mathsf H`$ と $`\lnot\mathsf H`$ | 15,000–30,000 | なし |
| M5 | 補題 B (第三階の超限再帰)、上端の述語、鎖、(S4) | 10,000–20,000 | 1y-wo-por の Por/ (型理論での同じ構成) |
| M6 | 結合と目標の定理 | 1,000–3,000 | |

合計は 6〜12 万行である。M3 と M4 が最も大きく、使える資産も少ない。

## 4. 依存とライセンス

- z2_eq_bm4 と hzyhhzy の proof-theoretic-ordinal-results には、ライセンスの表示がない。hzyhhzy と同じく、lake の依存として固定した版を取得するだけにし、コードは写さない。
- 1y-wo-por (Apache-2.0。Phyrion のコードの改変を含む) も lake の依存とする。コードを写したり改変したりする場合は、THIRDPARTY.md に出典と著作権表示を書く。
- ツールチェーンは z2_eq_bm4 に合わせて Lean v4.33.0-rc1 にした。1y-wo-por は v4.33.1 用だが、ZeroY/、OneY/、Por/BMS/ は Lean のコアしか import しないので、v4.33.0-rc1 でそのまま組めた (確かめた)。依存の版は [lakefile.toml](../lean/lakefile.toml) で固定している (z2_eq_bm4 は `fd800ec`、1y-wo-por は `d555ade`)。

## 5. 未確定の点

| 点 | 内容 |
|---|---|
| 場合 $`\lnot\mathsf H`$ の紙の証明 | 鎖が $`\kappa`$ 未満に収まることを、$`L`$ の中の正則性から導く議論は、まだ紙で細部まで書いていない。最初に upper.md を書き直す |
| 選択公理を使わない構成 | $`L`$ を使わずに $`\mathsf S`$ を示す方法があれば、M4 が要らなくなる。まだ検討していない |
| 算術化 | $`P`$ を Goucher の算術的な論理式として書くには、検査器と 1-Y の展開の計算を論理式にする必要がある |
| 展開の整礎性の import | 1y-wo-por の `Por.expansion_wellFounded` は展開の整礎性を無条件に証明している。しかし Por/ は Mathlib 全体を import し、共有している Mathlib (z2_eq_bm4 の版) は z2_eq_bm4 が使う部分しかビルドされていないので、組めなかった。今は (E2) と順序型の比較が `WellFounded Step` を仮定に取る。最後の結合の前に、この版の Mathlib 全体を用意するか、Por/ の必要な部分だけを組める形にするかを決める |
| 証書の形 | 導出の表 (各行が前の行を前提にする) にするか、有界な閉包の計算 (段数を証書にする) にするかを決める。内部での健全性はどちらも行または段についての帰納法になる。Goucher の Converse は前者 (Gödel の β 関数による事実の表) である |
| `pto₃` が自明でないこと | 標準モデルでの健全性から `pto₃ k` はどの表示の順序型以上でもあるが、表示の例 (たとえば $`\omega`$) はまだ作っていない。M2 と M3 の道具で作れる |

## 6. 次の作業

1. 1-3-3-3-2: 証書の符号と検査器を定め、自由な枠で導出できる事実には検査器が受理する符号があることを示す。符号の形は内部での健全性 (1-3-4-3-1) の証明に合わせて決める。
2. 1-3-3-4 と 1-3-2: 木 $`T`$ と Kleene–Brouwer 順序 $`P`$ を定め、子が親より小さいこと、$`P`$ が再帰的な線形順序であることを示す。
3. upper.md の書き直し: 意味の層を 1y-wo-por の $`R`$ に、補題 A を証書に替え、場合 $`\lnot\mathsf H`$ を細部まで書く。

Goucher の z2_eq_bm4 の Converse/ (約 12,000 行) は、BM4 について同じ形の議論 (自由に生成した枠、有限の証書、モデルの中での検査器の健全性) を形式化している。ライセンスの表示がないのでコードは写さず、import して使える部分 (たとえば `Source/Constructible/` の原始再帰的な関係の算術化) を使う。

ビルドは `lean/` で `leanman build` (または `lake build`) である。z2_eq_bm4 の Mathlib のキャッシュの取り方は z2_eq_bm4 の README にある。
