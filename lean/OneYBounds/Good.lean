import OneYBounds.Construct

/-!
# Good points, the chain, and replacing the top

`W` is a well-order code of a model of `Z2` and `U` the fixed point of
`Resemble.Rule` along `W` (the relation `R⁻` of docs/plan.md §2.4).

* `Good W U β δ`: `δ < β`, and every query of every layer that holds at height
  `β` holds at height `δ`.
* Lemma D (`chain_rule`): good points `δ < δ'` of the same top satisfy
  `R⁻(k, θ, δ, δ')` for all `k` and `θ ≤ δ`. An increasing sequence of good
  points is therefore a chain (S4), and with (S1)–(S3) of `Construct` the sets
  satisfy the supply sentence (`holds_of_good`).
* Lemma E (`replace`): let a predicate `SatUp` on queries say that a query holds
  above `ν`, and let a set `N` read with tag `t` say which keys hold there.
  If `N` is defined by the rule from `SatUp`, and `SatUp` holds exactly when a
  witness below `ν` exists whose needs read `N`, then below `ν` the relation
  `R⁻` with top `ν` agrees with `N`. `good_top` is the case of a countable top
  `b` with `N = U` and `t = b`.

`SatMix W A N γ t` is a query with a witness below `γ` whose atoms read `A` and
whose needs read `N` with top `t`; `Sat W H γ` is `SatMix W H H γ γ`.
-/

namespace OneYBounds.Good

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply Keys Resemble
open Z2BM4.DiagramColumns (Num Real below member pair succ)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder)

variable {M : Structure.{0,0,0,0} sig}

/-- A query holds with a witness below `γ`, atoms read in `A`, and needs read in
`N` with top `t`. -/
def SatMix (W : Code M) (A N : Real M) (γ t size al cut nl : Num M) (F : Real M) : Prop :=
  ∃ G, Supply.Func G ∧ Agree F G cut ∧ Below W G γ size ∧ Inc W G size ∧ Atoms A G al ∧
    Needs N G t nl

/-- `δ` is a good point below the top `β`. -/
def Good (W : Code M) (U : Real M) (β δ : Num M) : Prop := W.lt δ β ∧ ∀ K, RH U K δ δ β

/-- `δ` is a good point below the top `β` for the layers up to `bd`. -/
def GoodB (W : Code M) (U : Real M) (β δ bd : Num M) : Prop :=
  W.lt δ β ∧ ∀ K, below K (succ bd) → RH U K δ δ β

theorem Good.goodB {W : Code M} {U : Real M} {β δ : Num M} (h : Good W U β δ) (bd : Num M) :
    GoodB W U β δ bd :=
  ⟨h.1, fun K _ => h.2 K⟩

/-! ## Formulas -/

/-- The element (variable `0`) is a key `(l, ζ, x, ν)` with `ζ ≤ x < ν` at which
`U` and `N` (read with top `t`) differ; `ν` is variable `1` and `t` variable `2`. -/
def failF (U N Wf Wo : Nat) : Fm :=
  .ex (.ex (.ex (.and (.eq (.var 3) (keyT (.var 2) (.var 1) (.var 0) (.var 4)))
    (.and (.or (.eq (.var 1) (.var 0)) (wltF Wf Wo (.var 1) (.var 0)))
    (.and (wltF Wf Wo (.var 0) (.var 4))
      (.not (.iff (.mem (.var 3) U) (.mem (keyT (.var 2) (.var 1) (.var 0) (.var 5)) N))))))))

theorem holds_failF (U N Wf Wo : Nat) (ν : Nat → Num M) (μ : Nat → Real M) :
    (failF U N Wf Wo).holds ν μ ↔ ∃ l ζ x, ν 0 = key l ζ x (ν 1) ∧
      (ζ = x ∨ (Code.mk (μ Wf) (μ Wo)).lt ζ x) ∧ (Code.mk (μ Wf) (μ Wo)).lt x (ν 1) ∧
      ¬(member (ν 0) (μ U) ↔ member (key l ζ x (ν 2)) (μ N)) := by
  simp only [failF, Arith.Fm.holds, holds_wltF, Arith.Tm.val, Arith.push_zero, Arith.push_succ, key]

section Lemmas

variable (hM : Theory.Models M Z2)
include hM

/-! ## Moving a query -/

/-- A query moves to other sets and a higher height when its atoms and needs
move. A need of layer `K` has its root below `θ`, and its root is at most its
other coordinate. -/
theorem satMix_map {W : Code M} {A A' N N' : Real M} {γ γ' t t' size al cut nl K θ a : Num M}
    {F : Real M} (hok : DiagOK size al cut K nl) (hpar : Params W F θ a cut K nl)
    (hγ : ∀ v, W.lt v γ → W.lt v γ')
    (hat : ∀ l x y z, W.lt x γ → W.lt y γ → W.lt z γ → RH A l x y z → RH A' l x y z)
    (hnd : ∀ l x y, W.lt x γ → W.lt y γ → (x = y ∨ W.lt x y) → below l (succ K) →
      (l = K → W.lt x θ) → RH N l x y t → RH N' l x y t') :
    SatMix W A N γ t size al cut nl F → SatMix W A' N' γ' t' size al cut nl F := by
  rintro ⟨G, hf, hag, hbl, hinc, ⟨n, hn, hats⟩, ⟨m, hm, hnds⟩⟩
  obtain ⟨-, ⟨n0, hn0, hav⟩, ⟨m0, hm0, hnv⟩⟩ := hok
  obtain rfl := len_unique hM hn hn0
  obtain rfl := len_unique hM hm hm0
  -- the value of `G` at a column below `size`
  have val : ∀ i v, below i size → Val G i v → W.lt v γ := by
    intro i v hi hv
    obtain ⟨w, hw, hlt⟩ := hbl i hi
    rw [hf i v w hv hw]; exact hlt
  refine ⟨G, hf, hag, fun i hi => ?_, hinc, ⟨n, hn, fun idx hi => ?_⟩, ⟨m, hm, fun idx hi => ?_⟩⟩
  · obtain ⟨v, hv, hlt⟩ := hbl i hi
    exact ⟨v, hv, hγ v hlt⟩
  · obtain ⟨e, he, l, r, p, c, rfl, x, y, z, hx, hy, hz, hR⟩ := hats idx hi
    obtain ⟨e', he', l', r', p', c', h1, hrp, hpc, hcs⟩ := hav idx hi
    obtain rfl := at_unique hM he he'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, h3⟩ := Z2BM4.DiagramPairing.injective hM h2
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h3
    have hps : below p size := Z2BM4.DiagramPairing.below_trans hM hpc hcs
    have hrs : below r size := Sound.below_of_le_below hM hrp hps
    exact ⟨_, he, l, r, p, c, rfl, x, y, z, hx, hy, hz,
      hat l x y z (val r x hrs hx) (val p y hps hy) (val c z hcs hz) hR⟩
  · obtain ⟨d, hd, l, r, p, rfl, x, y, hx, hy, hR⟩ := hnds idx hi
    obtain ⟨d', hd', l', r', p', h1, hrp, hps, hlK, hcut⟩ := hnv idx hi
    obtain rfl := at_unique hM hd hd'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h2
    have hrs : below r size := Sound.below_of_le_below hM hrp hps
    have hxy : x = y ∨ W.lt x y := by
      rcases (Z2BM4.DiagramColumns.below_succ hM r p).mp hrp with h | rfl
      · obtain ⟨a', b', ha', hb', hab⟩ := hinc p hps r h
        obtain rfl := hf r x a' hx ha'
        obtain rfl := hf p y b' hy hb'
        exact .inr hab
      · exact .inl (hf r x y hx hy)
    have named : l = K → W.lt x θ := by
      rintro rfl
      obtain ⟨-, -, ⟨k0, hk0, hnm⟩⟩ := hpar
      obtain rfl := len_unique hM hk0 hm
      obtain ⟨d2, hd2, l2, r2, p2, h4, hv⟩ := hnm idx hi
      obtain rfl := at_unique hM hd hd2
      obtain ⟨rfl, h5⟩ := Z2BM4.DiagramPairing.injective hM h4
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h5
      obtain ⟨v, hv, hvθ⟩ := hv rfl
      rw [hf r x v hx (hag r (hcut rfl) v hv)]; exact hvθ
    exact ⟨_, hd, l, r, p, rfl, x, y, hx, hy,
      hnd l x y (val r x hrs hx) (val p y hps hy) hxy hlK named hR⟩

/-- A query of layer `l` is a query of layer `l + 1`. -/
theorem diagOK_succ {size al cut l nl : Num M} (hok : DiagOK size al cut l nl) :
    DiagOK size al cut (succ l) nl := by
  obtain ⟨hc, hal, m, hm, hnv⟩ := hok
  refine ⟨hc, hal, m, hm, fun i hi => ?_⟩
  obtain ⟨d, hd, l', r, p, rfl, hrp, hps, hl, -⟩ := hnv i hi
  refine ⟨_, hd, l', r, p, rfl, hrp, hps, (Z2BM4.DiagramColumns.below_succ hM l' (succ l)).mpr
    (.inl hl), fun h => ?_⟩
  subst h
  exact absurd hl (Z2BM4.DiagramPairing.below_irrefl hM _)

/-- Parameters below `x < δ` of a query of layer `l` are parameters below `δ`
of the query as one of layer `l + 1`, which has no named roots. -/
theorem params_succ {W : Code M} (wo : IsWellOrder W) {F : Real M}
    {size al cut l nl ζ x δ : Num M} (hok : DiagOK size al cut l nl)
    (hpar : Params W F ζ x cut l nl) (hxδ : W.lt x δ) : Params W F δ δ cut (succ l) nl := by
  obtain ⟨hf, hb, -⟩ := hpar
  obtain ⟨-, -, m, hm, hnv⟩ := hok
  refine ⟨hf, fun i hi => ?_, m, hm, fun idx hi => ?_⟩
  · obtain ⟨v, hv, hlt⟩ := hb i hi
    exact ⟨v, hv, wo.trans hlt hxδ⟩
  · obtain ⟨d, hd, l', r, p, rfl, -, -, hl, -⟩ := hnv idx hi
    refine ⟨_, hd, l', r, p, rfl, fun h => ?_⟩
    subst h
    exact absurd hl (Z2BM4.DiagramPairing.below_irrefl hM _)

omit hM in
/-- Parameters below `x` are parameters below any `y > x`. -/
theorem params_raise {W : Code M} (wo : IsWellOrder W) {F : Real M}
    {cut K nl θ x y : Num M} (hpar : Params W F θ x cut K nl) (hxy : W.lt x y) :
    Params W F θ y cut K nl := by
  obtain ⟨hf, hb, hn⟩ := hpar
  exact ⟨hf, fun i hi => let ⟨v, hv, hlt⟩ := hb i hi; ⟨v, hv, wo.trans hlt hxy⟩, hn⟩

omit hM in
/-- Named roots below `θ ≤ δ` are named roots below `δ`. -/
theorem params_named {W : Code M} (wo : IsWellOrder W) {F : Real M}
    {cut K nl θ δ a : Num M} (hpar : Params W F θ a cut K nl) (hθ : θ = δ ∨ W.lt θ δ) :
    Params W F δ a cut K nl := by
  rcases hθ with rfl | hθ
  · exact hpar
  obtain ⟨hf, hb, n, hn, hnm⟩ := hpar
  refine ⟨hf, hb, n, hn, fun idx hi => ?_⟩
  obtain ⟨d, hd, l, r, p, rfl, hv⟩ := hnm idx hi
  exact ⟨_, hd, l, r, p, rfl, fun h => let ⟨v, hv, hlt⟩ := hv h; ⟨v, hv, wo.trans hlt hθ⟩⟩

variable {W : Code M} (wo : IsWellOrder W) {U : Real M}
  (hU : ∀ K θ a b, RH U K θ a b ↔ Rule W U K θ a b)
include wo hU

/-! ## Lemma D -/

/-- A key with top `δ'` holds with top `β` when every query of the next layer
reflects from `β` to `δ'`. -/
theorem up {β δ' l ζ x : Num M} (hδ'β : W.lt δ' β) (hgood : RH U (succ l) δ' δ' β)
    (hxδ' : W.lt x δ') (h : RH U l ζ x δ') : RH U l ζ x β := by
  obtain ⟨hζx, -, hr⟩ := (hU l ζ x δ').mp h
  obtain ⟨-, -, hr'⟩ := (hU (succ l) δ' δ' β).mp hgood
  exact (hU l ζ x β).mpr ⟨hζx, wo.trans hxδ' hδ'β, fun size al cut nl F hok hpar hsat =>
    hr size al cut nl F hok hpar
      (hr' size al cut nl F (diagOK_succ hM hok) (params_succ hM wo hok hpar hxδ') hsat)⟩

/-- Lemma D: good points `δ < δ'` of the top `β` for the layers up to `bd`
satisfy `R⁻(K, θ, δ, δ')` for `K < bd` and `θ ≤ δ`. -/
theorem chain_rule {β δ δ' θ K bd : Num M} (hδ : GoodB W U β δ bd) (hδ' : GoodB W U β δ' bd)
    (hK : below K bd) (hlt : W.lt δ δ') (hθ : θ = δ ∨ W.lt θ δ) : RH U K θ δ δ' := by
  have hsl : ∀ l, below l (succ K) → below (succ l) (succ bd) := fun l hl =>
    (Model.le_iff_below_succ hM).mp ((Model.below_iff_succ_le hM).mp
      (Sound.below_of_le_below hM hl hK))
  refine (hU K θ δ δ').mpr ⟨hθ, hlt, fun size al cut nl F hok hpar hsat => ?_⟩
  have hsatβ : Sat W U β size al cut nl F :=
    satMix_map hM hok hpar (fun v hv => wo.trans hv hδ'.1) (fun _ _ _ _ _ _ _ h => h)
      (fun l x y _ hy _ hl _ h => up hM wo hU hδ'.1 (hδ'.2 (succ l) (hsl l hl)) hy h) hsat
  obtain ⟨-, -, hr⟩ := (hU K δ δ β).mp
    (hδ.2 K ((Z2BM4.DiagramColumns.below_succ hM K bd).mpr (.inl hK)))
  exact hr size al cut nl F hok (params_named wo hpar hθ) hsatβ

/-- An increasing sequence of good points satisfies the relations of (S4). -/
theorem chain_of_good {β bd : Num M} {c : Real M} (hf : Supply.Func c)
    (hgood : ∀ n a, Val c n a → GoodB W U β a bd)
    (hinc : ∀ j i a b, below i j → Val c i a → Val c j b → W.lt a b) :
    ∀ k r p q a b d, below k bd → below r (succ p) → below p q → Val c r a → Val c p b →
      Val c q d → RH U k a b d := by
  intro k r p q a b d hk hrp hpq ha hb hd
  refine chain_rule hM wo hU (hgood p b hb) (hgood q d hd) hk (hinc q p b d hpq hb hd) ?_
  rcases (Z2BM4.DiagramColumns.below_succ hM r p).mp hrp with h | rfl
  · exact .inr (hinc p r a b h ha hb)
  · exact .inl (hf r a b ha hb)

omit hU in
/-- The supply sentence: the labels of `W` with an increasing sequence of good
points of one top. -/
theorem holds_of_good {S : Data M} (hal : S.al = W.field) (hlt : ∀ a b, S.Lt a b ↔ W.lt a b)
    (hR : ∀ K θ a b, S.R K θ a b ↔ Rule W S.rr K θ a b) {β bd : Num M} {c : Real M}
    (hf : Supply.Func c) (htot : ∀ n, ∃ a, Val c n a)
    (hgood : ∀ n a, Val c n a → GoodB W S.rr β a bd)
    (hinc : ∀ j i a b, below i j → Val c i a → Val c j b → W.lt a b) :
    Supply.Holds ⟨S.al, S.pr, S.rr, c⟩ bd := by
  obtain ⟨htr, hwf, hst, hwk, hrf⟩ := Construct.holds_of_data hM wo (S := ⟨S.al, S.pr, S.rr, c⟩)
    hal hlt hR
  refine ⟨htr, hwf, hst, hwk, hrf, hf, fun n => ?_, fun j i a b hij ha hb => (hlt a b).mpr
    (hinc j i a b hij ha hb), chain_of_good hM wo hR hf hgood hinc⟩
  obtain ⟨a, ha⟩ := htot n
  refine ⟨a, ha, ?_⟩
  show member a S.al
  rw [hal]
  exact (hgood n a ha).1.1

/-! ## Lemma E -/

/-- Lemma E: replacing the top. Below `ν`, the relation `R⁻` with top `ν` agrees
with the set `N` read with tag `t`, when `N` is given by the rule from `SatUp`
and `SatUp` is the existence of a witness below `ν` whose needs read `N`. -/
theorem replace {N : Real M} {ν t : Num M} (fν : member ν W.field) (Lay : Num M → Prop)
    (hLay : ∀ l l', Lay l → below l' (succ l) → Lay l')
    (SatUp : Num M → Num M → Num M → Num M → Real M → Prop)
    (hP : ∀ l ζ x, Lay l → (ζ = x ∨ W.lt ζ x) → W.lt x ν → (RH N l ζ x t ↔
      ∀ size al cut nl F, DiagOK size al cut l nl → Params W F ζ x cut l nl →
        SatUp size al cut nl F → Sat W U x size al cut nl F))
    (hstar : ∀ size al cut nl F K θ, Lay K → DiagOK size al cut K nl →
      Params W F θ ν cut K nl → (SatUp size al cut nl F ↔ SatMix W U N ν t size al cut nl F)) :
    ∀ l ζ x, Lay l → (ζ = x ∨ W.lt ζ x) → W.lt x ν → (RH U l ζ x ν ↔ RH N l ζ x t) := by
  obtain ⟨C⟩ := keyCode hM W
  obtain ⟨X, hX⟩ := Arith.setOf hM (failF 0 1 2 3)
    (push ν (push t (fun _ => Z2BM4.DiagramColumns.zero M))) (push U (push N (wμ W)))
    (fun s => ∃ l ζ x, s = key l ζ x ν ∧ (ζ = x ∨ W.lt ζ x) ∧ W.lt x ν ∧
      ¬(member s U ↔ member (key l ζ x t) N))
    (fun s => holds_failF 0 1 2 3 _ _)
  have fζ : ∀ {ζ x : Num M}, (ζ = x ∨ W.lt ζ x) → W.lt x ν → member ζ W.field := by
    intro ζ x h hx
    rcases h with rfl | h
    · exact hx.1
    · exact h.1
  intro l₀ ζ₀ x₀ hL₀ h0 h1
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨p, -, hpX, hmin⟩ := minimum hM C wo X ⟨key l₀ ζ₀ x₀ ν,
    (C.field_iff _).mpr ⟨l₀, ζ₀, x₀, ν, rfl, fζ h0 h1, h1.1, fν⟩,
    (hX _).mpr ⟨l₀, ζ₀, x₀, rfl, h0, h1, hne⟩⟩
  obtain ⟨l, ζ, x, rfl, hζx, hxν, hfail⟩ := (hX _).mp hpX
  -- the least failing key is in a layer of `Lay`
  have hLl : Lay l := by
    rcases Z2BM4.DiagramPairing.below_trichotomy hM l₀ l with h | h | h
    · exact (hmin _ ((lt_key hM C).mpr ⟨⟨fζ h0 h1, h1.1, fν⟩, ⟨fζ hζx hxν, hxν.1, fν⟩,
        .inr ⟨rfl, .inl h⟩⟩) ((hX _).mpr ⟨l₀, ζ₀, x₀, rfl, h0, h1, hne⟩)).elim
    · exact h ▸ hL₀
    · exact hLay l₀ l hL₀ ((Z2BM4.DiagramColumns.below_succ hM l l₀).mpr (.inl h))
  -- the keys below `(l, ζ, x, ν)` agree
  have below_ok : ∀ l' ζ' x', (ζ' = x' ∨ W.lt ζ' x') → W.lt x' ν →
      (below l' l ∨ (l' = l ∧ W.lt ζ' ζ)) → (RH U l' ζ' x' ν ↔ RH N l' ζ' x' t) := by
    intro l' ζ' x' h0' h1' hs
    refine Classical.byContradiction fun hne' => hmin (key l' ζ' x' ν)
      ((lt_key hM C).mpr ⟨⟨fζ h0' h1', h1'.1, fν⟩, ⟨fζ hζx hxν, hxν.1, fν⟩, .inr ⟨rfl, hs⟩⟩)
      ((hX _).mpr ⟨l', ζ', x', rfl, h0', h1', hne'⟩)
  have layer : ∀ {l' x'}, below l' (succ l) → (l' = l → W.lt x' ζ) →
      (below l' l ∨ (l' = l ∧ W.lt x' ζ)) := by
    intro l' x' hl hK
    rcases (Z2BM4.DiagramColumns.below_succ hM l' l).mp hl with h | rfl
    · exact .inl h
    · exact .inr ⟨rfl, hK rfl⟩
  -- a query of layer `l` with named roots below `ζ` reads `U` and `N` alike
  have sat_iff : ∀ size al cut nl F, DiagOK size al cut l nl → Params W F ζ x cut l nl →
      (Sat W U ν size al cut nl F ↔ SatMix W U N ν t size al cut nl F) := by
    intro size al cut nl F hok hpar
    constructor
    · exact satMix_map hM hok hpar (fun _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun l' x' y' _ hy hxy hl hK h => (below_ok l' x' y' hxy hy (layer hl hK)).mp h)
    · exact satMix_map hM hok hpar (fun _ h => h) (fun _ _ _ _ _ _ _ h => h)
        (fun l' x' y' _ hy hxy hl hK h => (below_ok l' x' y' hxy hy (layer hl hK)).mpr h)
  apply hfail
  show RH U l ζ x ν ↔ RH N l ζ x t
  rw [hU l ζ x ν, hP l ζ x hLl hζx hxν]
  constructor
  · rintro ⟨-, -, hr⟩ size al cut nl F hok hpar hup
    exact hr size al cut nl F hok hpar ((sat_iff size al cut nl F hok hpar).mpr
      ((hstar size al cut nl F l ζ hLl hok (params_raise wo hpar hxν)).mp hup))
  · intro h
    exact ⟨hζx, hxν, fun size al cut nl F hok hpar hs => h size al cut nl F hok hpar
      ((hstar size al cut nl F l ζ hLl hok (params_raise wo hpar hxν)).mpr
        ((sat_iff size al cut nl F hok hpar).mp hs))⟩

/-- Under the hypotheses of Lemma E, a query with parameters below `ν` that
holds above `ν` holds at height `ν`. -/
theorem sat_down {N : Real M} {ν t : Num M} (fν : member ν W.field) (Lay : Num M → Prop)
    (hLay : ∀ l l', Lay l → below l' (succ l) → Lay l')
    (SatUp : Num M → Num M → Num M → Num M → Real M → Prop)
    (hP : ∀ l ζ x, Lay l → (ζ = x ∨ W.lt ζ x) → W.lt x ν → (RH N l ζ x t ↔
      ∀ size al cut nl F, DiagOK size al cut l nl → Params W F ζ x cut l nl →
        SatUp size al cut nl F → Sat W U x size al cut nl F))
    (hstar : ∀ size al cut nl F K θ, Lay K → DiagOK size al cut K nl →
      Params W F θ ν cut K nl → (SatUp size al cut nl F ↔ SatMix W U N ν t size al cut nl F))
    {size al cut nl K θ : Num M} {F : Real M} (hK : Lay K) (hok : DiagOK size al cut K nl)
    (hpar : Params W F θ ν cut K nl) (h : SatUp size al cut nl F) :
    Sat W U ν size al cut nl F :=
  satMix_map hM hok hpar (fun _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun l x y _ hy hxy hl _ h =>
      (replace hM wo hU fν Lay hLay SatUp hP hstar l x y (hLay K l hK hl) hxy hy).mpr h)
    ((hstar size al cut nl F K θ hK hok hpar).mp h)

/-- Lemma E for a countable top `b > ν`: if every query with parameters below `ν`
that holds at height `b` has a witness below `ν` (with its needs at top `b`),
then `ν` is a good point of `b`, and below `ν` the tops `ν` and `b` agree. -/
theorem good_top {ν b : Num M} (hνb : W.lt ν b)
    (hwit : ∀ size al cut nl F K θ, DiagOK size al cut K nl → Params W F θ ν cut K nl →
      Sat W U b size al cut nl F → SatMix W U U ν b size al cut nl F) :
    Good W U b ν ∧
      ∀ l ζ x, (ζ = x ∨ W.lt ζ x) → W.lt x ν → (RH U l ζ x ν ↔ RH U l ζ x b) := by
  have hP : ∀ l ζ x, True → (ζ = x ∨ W.lt ζ x) → W.lt x ν → (RH U l ζ x b ↔
      ∀ size al cut nl F, DiagOK size al cut l nl → Params W F ζ x cut l nl →
        Sat W U b size al cut nl F → Sat W U x size al cut nl F) := by
    intro l ζ x _ hζx hxν
    rw [hU l ζ x b]
    exact ⟨fun h => h.2.2, fun h => ⟨hζx, wo.trans hxν hνb, h⟩⟩
  have hstar : ∀ size al cut nl F K θ, True → DiagOK size al cut K nl →
      Params W F θ ν cut K nl → (Sat W U b size al cut nl F ↔ SatMix W U U ν b size al cut nl F) := by
    intro size al cut nl F K θ _ hok hpar
    exact ⟨hwit size al cut nl F K θ hok hpar, satMix_map hM hok hpar
      (fun _ h => wo.trans h hνb) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)⟩
  have fν : member ν W.field := hνb.1
  have hLay : ∀ l l' : Num M, True → below l' (succ l) → True := fun _ _ _ _ => trivial
  refine ⟨⟨hνb, fun K => (hU K ν ν b).mpr ⟨.inl rfl, hνb, fun size al cut nl F hok hpar hs =>
    sat_down hM wo hU fν (fun _ => True) hLay (Sat W U b) hP hstar trivial hok hpar hs⟩⟩,
    fun l ζ x => replace hM wo hU fν (fun _ => True) hLay (Sat W U b) hP hstar l ζ x trivial⟩

end Lemmas

end OneYBounds.Good
