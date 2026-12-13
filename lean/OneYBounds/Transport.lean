import OneYBounds.Good

/-!
# `R⁻` does not depend on the well-order code

`PIso W W' P` says that the set `P` is the graph of an isomorphism between an
initial segment of `W` and one of `W'`; the segments may contain their tops.
`transport`: the fixed points of `Resemble.Rule` along `W` and `W'` agree at
keys whose coordinates correspond under `P`. With `P` the identity on a segment
this is the uniqueness of the fixed point; with `P` an isomorphism of the
segments up to `b` and `b'` it says that `R⁻` is a relation of countable
ordinals, independent of their codes.

The proof takes a least key of `W` at which the two sides differ. At that key the
rule of `W` and the rule of `W'` correspond: parameters and witnesses move along
`P` (`sat_along`) and back along the inverse graph, and the keys they read are
below the least key.
-/

namespace OneYBounds.Transport

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply Keys Resemble
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder)

variable {M : Structure.{0,0,0,0} sig}

/-- `P` is the graph of an isomorphism between initial segments of `W` and `W'`. -/
structure PIso (W W' : Code M) (P : Real M) : Prop where
  dom : ∀ x y, column P x y → member x W.field ∧ member y W'.field
  iso : ∀ x y z w, column P x y → column P z w → (x = z ↔ y = w) ∧ (W.lt x z ↔ W'.lt y w)
  downL : ∀ x y z, column P x y → W.lt z x → ∃ w, column P z w
  downR : ∀ x y w, column P x y → W'.lt w y → ∃ z, column P z w

/-! ## Formulas -/

/-- The element (variable `0`) is `(i, v')` with `i` below `size` (variable `1`),
`G(i) = v` and `P(v) = v'`. -/
def compF (P G : Nat) : Fm :=
  .ex (.ex (.ex (.and (.eq (.var 3) (pr (.var 2) (.var 0))) (.and (.lt (.var 2) (.var 4))
    (.and (.mem (pr (.var 2) (.var 1)) G) (.mem (pr (.var 1) (.var 0)) P))))))

/-- The element (variable `0`) is `(y, x)` with `(x, y)` in `P`. -/
def invF (P : Nat) : Fm :=
  .ex (.ex (.and (.eq (.var 2) (pr (.var 0) (.var 1))) (.mem (pr (.var 1) (.var 0)) P)))

/-- The element (variable `0`) is a key `(K, θ, a, b)` whose coordinates have
images `θ', a', b'` under `P`, with `U` and `U'` differing there. -/
def failF (U U' P : Nat) : Fm :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.and (.eq (.var 7) (keyT (.var 6) (.var 5) (.var 4) (.var 3)))
    (.and (.mem (pr (.var 5) (.var 2)) P) (.and (.mem (pr (.var 4) (.var 1)) P)
    (.and (.mem (pr (.var 3) (.var 0)) P)
      (.not (.iff (.mem (.var 7) U) (.mem (keyT (.var 6) (.var 2) (.var 1) (.var 0)) U')))))))))))))

theorem holds_compF (P G : Nat) (ν : Nat → Num M) (μ : Nat → Real M) :
    (compF P G).holds ν μ ↔ ∃ i v v', ν 0 = pair i v' ∧ below i (ν 1) ∧
      member (pair i v) (μ G) ∧ member (pair v v') (μ P) := by
  simp only [compF, Arith.Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ]

theorem holds_invF (P : Nat) (ν : Nat → Num M) (μ : Nat → Real M) :
    (invF P).holds ν μ ↔ ∃ x y, ν 0 = pair y x ∧ member (pair x y) (μ P) := by
  simp only [invF, Arith.Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ]

theorem holds_failF (U U' P : Nat) (ν : Nat → Num M) (μ : Nat → Real M) :
    (failF U U' P).holds ν μ ↔ ∃ K θ a b θ' a' b', ν 0 = key K θ a b ∧
      member (pair θ θ') (μ P) ∧ member (pair a a') (μ P) ∧ member (pair b b') (μ P) ∧
      ¬(member (ν 0) (μ U) ↔ member (key K θ' a' b') (μ U')) := by
  simp only [failF, Arith.Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ, key]

section Lemmas

variable (hM : Theory.Models M Z2)
include hM

/-- The composite of a function with `P`, below `size`. -/
theorem exists_comp (P G : Real M) (size : Num M) : ∃ G' : Real M, ∀ i v',
    Val G' i v' ↔ below i size ∧ ∃ v, Val G i v ∧ column P v v' := by
  obtain ⟨G', hG'⟩ := Arith.setOf hM (compF 0 1)
    (push size (fun _ => Z2BM4.DiagramColumns.zero M)) (push P (push G (fun _ => P)))
    (fun e => ∃ i v v', e = pair i v' ∧ below i size ∧ member (pair i v) G ∧
      member (pair v v') P) (fun e => holds_compF 0 1 _ _)
  refine ⟨G', fun i v' => ?_⟩
  show member (pair i v') G' ↔ _
  rw [hG']
  constructor
  · rintro ⟨i', v, v'', h, hi, hv, hp⟩
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h
    exact ⟨hi, v, hv, hp⟩
  · rintro ⟨hi, v, hv, hp⟩
    exact ⟨i, v, v', rfl, hi, hv, hp⟩

/-- The inverse graph of a partial isomorphism is a partial isomorphism. -/
theorem exists_inv {W W' : Code M} {P : Real M} (hP : PIso W W' P) :
    ∃ Q : Real M, (∀ x y, column Q y x ↔ column P x y) ∧ PIso W' W Q := by
  obtain ⟨Q, hQ⟩ := Arith.setOf hM (invF 0) (fun _ => Z2BM4.DiagramColumns.zero M)
    (fun _ => P) (fun e => ∃ x y, e = pair y x ∧ member (pair x y) P)
    (fun e => holds_invF 0 _ _)
  have hcol : ∀ x y, column Q y x ↔ column P x y := by
    intro x y
    show member (pair y x) Q ↔ member (pair x y) P
    rw [hQ]
    constructor
    · rintro ⟨x', y', h, hp⟩
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h
      exact hp
    · exact fun hp => ⟨x, y, rfl, hp⟩
  refine ⟨Q, hcol, ⟨fun y x h => ?_, fun y x w z h1 h2 => ?_, fun y x w h hw => ?_,
    fun y x z h hz => ?_⟩⟩
  · obtain ⟨hx, hy⟩ := hP.dom x y ((hcol x y).mp h)
    exact ⟨hy, hx⟩
  · obtain ⟨he, hl⟩ := hP.iso x y z w ((hcol x y).mp h1) ((hcol z w).mp h2)
    exact ⟨he.symm, hl.symm⟩
  · obtain ⟨z, hz⟩ := hP.downR x y w ((hcol x y).mp h) hw
    exact ⟨z, (hcol z w).mpr hz⟩
  · obtain ⟨w, hw⟩ := hP.downL x y z ((hcol x y).mp h) hz
    exact ⟨w, (hcol z w).mpr hw⟩

/-- A satisfied query moves along `P` when its atoms and needs do. The
parameters `F'` are the images of `F` below `cut`. -/
theorem sat_along {W W' : Code M} {P : Real M} (hP : PIso W W' P) {U U' : Real M}
    {γ γ' size al cut nl K θ a : Num M} {F F' : Real M} (hγ : column P γ γ')
    (hok : DiagOK size al cut K nl) (hpar : Params W F θ a cut K nl)
    (hF' : Supply.Func F') (hFF' : ∀ i, below i cut → ∀ v, Val F i v → ∃ v', Val F' i v' ∧ column P v v')
    (hat : ∀ l x y z x' y' z', W.lt x γ → W.lt y γ → W.lt z γ → column P x x' → column P y y' →
      column P z z' → RH U l x y z → RH U' l x' y' z')
    (hnd : ∀ l x y x' y', W.lt x γ → W.lt y γ → below l (succ K) → (l = K → W.lt x θ) →
      column P x x' → column P y y' → RH U l x y γ → RH U' l x' y' γ') :
    Sat W U γ size al cut nl F → Sat W' U' γ' size al cut nl F' := by
  rintro ⟨G, hf, hag, hbl, hinc, ⟨n, hn, hats⟩, ⟨m, hm, hnds⟩⟩
  obtain ⟨G', hG'⟩ := exists_comp hM P G size
  obtain ⟨hcut, ⟨n0, hn0, hav⟩, ⟨m0, hm0, hnv⟩⟩ := hok
  obtain rfl := len_unique hM hn hn0
  obtain rfl := len_unique hM hm hm0
  -- the value of `G` at a column below `size`
  have val : ∀ i v, below i size → Val G i v → W.lt v γ := by
    intro i v hi hv
    obtain ⟨w, hw, hlt⟩ := hbl i hi
    rw [hf i v w hv hw]; exact hlt
  -- its image
  have img : ∀ i v, below i size → Val G i v → ∃ v', column P v v' ∧ Val G' i v' := by
    intro i v hi hv
    obtain ⟨v', hv'⟩ := hP.downL γ γ' v hγ (val i v hi hv)
    exact ⟨v', hv', (hG' i v').mpr ⟨hi, v, hv, hv'⟩⟩
  have back : ∀ i v', Val G' i v' → ∃ v, Val G i v ∧ column P v v' := fun i v' h =>
    ((hG' i v').mp h).2
  refine ⟨G', fun i v₁ v₂ h1 h2 => ?_, fun i hi v' hv' => ?_, fun i hi => ?_,
    fun j hj i hi => ?_, ⟨n, hn, fun idx hi => ?_⟩, ⟨m, hm, fun idx hi => ?_⟩⟩
  · obtain ⟨w₁, hw₁, hp₁⟩ := back i v₁ h1
    obtain ⟨w₂, hw₂, hp₂⟩ := back i v₂ h2
    exact ((hP.iso w₁ v₁ w₂ v₂ hp₁ hp₂).1).mp (hf i w₁ w₂ hw₁ hw₂)
  · obtain ⟨v, hv, -⟩ := hpar.2.1 i hi
    obtain ⟨v'', hv'', hp⟩ := hFF' i hi v hv
    obtain rfl := hF' i v' v'' hv' hv''
    exact (hG' i v').mpr ⟨Z2BM4.DiagramPairing.below_trans hM hi hcut, v, hag i hi v hv, hp⟩
  · obtain ⟨v, hv, hlt⟩ := hbl i hi
    obtain ⟨v', hp, hv'⟩ := img i v hi hv
    exact ⟨v', hv', ((hP.iso v v' γ γ' hp hγ).2).mp hlt⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := hinc j hj i hi
    obtain ⟨x', hpx, hx'⟩ := img i x (Z2BM4.DiagramPairing.below_trans hM hi hj) hx
    obtain ⟨y', hpy, hy'⟩ := img j y hj hy
    exact ⟨x', y', hx', hy', ((hP.iso x x' y y' hpx hpy).2).mp hxy⟩
  · obtain ⟨e, he, l, r, p, c, rfl, x, y, z, hx, hy, hz, hR⟩ := hats idx hi
    obtain ⟨e', he', l', r', p', c', h1, hrp, hpc, hcs⟩ := hav idx hi
    obtain rfl := at_unique hM he he'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, h3⟩ := Z2BM4.DiagramPairing.injective hM h2
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h3
    have hps : below p size := Z2BM4.DiagramPairing.below_trans hM hpc hcs
    have hrs : below r size := Sound.below_of_le_below hM hrp hps
    obtain ⟨x', hpx, hx'⟩ := img r x hrs hx
    obtain ⟨y', hpy, hy'⟩ := img p y hps hy
    obtain ⟨z', hpz, hz'⟩ := img c z hcs hz
    exact ⟨_, he, l, r, p, c, rfl, x', y', z', hx', hy', hz',
      hat l x y z x' y' z' (val r x hrs hx) (val p y hps hy) (val c z hcs hz) hpx hpy hpz hR⟩
  · obtain ⟨d, hd, l, r, p, rfl, x, y, hx, hy, hR⟩ := hnds idx hi
    obtain ⟨d', hd', l', r', p', h1, hrp, hps, hlK, hcutr⟩ := hnv idx hi
    obtain rfl := at_unique hM hd hd'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h2
    have hrs : below r size := Sound.below_of_le_below hM hrp hps
    have named : l = K → W.lt x θ := by
      rintro rfl
      obtain ⟨-, -, ⟨k0, hk0, hnm⟩⟩ := hpar
      obtain rfl := len_unique hM hk0 hm
      obtain ⟨d2, hd2, l2, r2, p2, h4, hv⟩ := hnm idx hi
      obtain rfl := at_unique hM hd hd2
      obtain ⟨rfl, h5⟩ := Z2BM4.DiagramPairing.injective hM h4
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h5
      obtain ⟨v, hv, hvθ⟩ := hv rfl
      rw [hf r x v hx (hag r (hcutr rfl) v hv)]; exact hvθ
    obtain ⟨x', hpx, hx'⟩ := img r x hrs hx
    obtain ⟨y', hpy, hy'⟩ := img p y hps hy
    exact ⟨_, hd, l, r, p, rfl, x', y', hx', hy',
      hnd l x y x' y' (val r x hrs hx) (val p y hps hy) hlK named hpx hpy hR⟩

/-- Parameters move along `P`: the images `F'` of parameters below `a` with
named roots below `θ` are parameters below `a'` with named roots below `θ'`. -/
theorem params_along {W W' : Code M} {P : Real M} (hP : PIso W W' P)
    {θ a θ' a' cut K nl size al : Num M} {F F' : Real M} (hθ : column P θ θ') (ha : column P a a')
    (hok : DiagOK size al cut K nl) (hpar : Params W F θ a cut K nl) (hF' : Supply.Func F')
    (hFF' : ∀ i, below i cut → ∀ v, Val F i v → ∃ v', Val F' i v' ∧ column P v v') :
    Params W' F' θ' a' cut K nl := by
  obtain ⟨hf, hb, n, hn, hnm⟩ := hpar
  obtain ⟨hcut, -, ⟨m0, hm0, hnv⟩⟩ := hok
  refine ⟨hF', fun i hi => ?_, n, hn, fun idx hi => ?_⟩
  · obtain ⟨v, hv, hlt⟩ := hb i hi
    obtain ⟨v', hv', hp⟩ := hFF' i hi v hv
    exact ⟨v', hv', ((hP.iso v v' a a' hp ha).2).mp hlt⟩
  · obtain ⟨d, hd, l, r, p, rfl, hv⟩ := hnm idx hi
    obtain rfl := len_unique hM hn hm0
    obtain ⟨d', hd', l', r', p', h1, -, -, -, hcutr⟩ := hnv idx hi
    obtain rfl := at_unique hM hd hd'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h2
    refine ⟨_, hd, l, r, p, rfl, fun hl => ?_⟩
    obtain ⟨v, hv, hlt⟩ := hv hl
    obtain ⟨v', hv', hp⟩ := hFF' r (hcutr hl) v hv
    exact ⟨v', hv', ((hP.iso v v' θ θ' hp hθ).2).mp hlt⟩

variable {W W' : Code M} (wo : IsWellOrder W) {U U' : Real M}
  (hU : ∀ K θ a b, RH U K θ a b ↔ Rule W U K θ a b)
  (hU' : ∀ K θ a b, RH U' K θ a b ↔ Rule W' U' K θ a b)
include wo hU hU'

/-- The fixed points of the rule along `W` and `W'` agree at keys that
correspond under `P`. -/
theorem transport {P : Real M} (hP : PIso W W' P) :
    ∀ K θ a b θ' a' b', column P θ θ' → column P a a' → column P b b' →
      (RH U K θ a b ↔ RH U' K θ' a' b') := by
  obtain ⟨C⟩ := keyCode hM W
  obtain ⟨Q, hQ, hQi⟩ := exists_inv hM hP
  obtain ⟨X, hX⟩ := Arith.setOf hM (failF 0 1 2) (fun _ => Z2BM4.DiagramColumns.zero M)
    (push U (push U' (fun _ => P)))
    (fun t => ∃ K θ a b θ' a' b', t = key K θ a b ∧ column P θ θ' ∧ column P a a' ∧
      column P b b' ∧ ¬(member t U ↔ member (key K θ' a' b') U'))
    (fun t => holds_failF 0 1 2 _ _)
  intro K₀ θ₀ a₀ b₀ θ₀' a₀' b₀' h1 h2 h3
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨t, -, htX, hmin⟩ := minimum hM C wo X ⟨key K₀ θ₀ a₀ b₀,
    (C.field_iff _).mpr ⟨K₀, θ₀, a₀, b₀, rfl, (hP.dom _ _ h1).1, (hP.dom _ _ h2).1,
      (hP.dom _ _ h3).1⟩, (hX _).mpr ⟨K₀, θ₀, a₀, b₀, θ₀', a₀', b₀', rfl, h1, h2, h3, hne⟩⟩
  obtain ⟨K, θ, a, b, θ', a', b', rfl, hθ, ha, hb, hfail⟩ := (hX _).mp htX
  -- the keys below `(K, θ, a, b)` agree
  have below_ok : ∀ l x y z x' y' z', column P x x' → column P y y' → column P z z' →
      Step W l x z K θ b → (RH U l x y z ↔ RH U' l x' y' z') := by
    intro l x y z x' y' z' hx hy hz hs
    refine Classical.byContradiction fun hne' => hmin (key l x y z)
      ((lt_key hM C).mpr ⟨⟨(hP.dom _ _ hx).1, (hP.dom _ _ hy).1, (hP.dom _ _ hz).1⟩,
        ⟨(hP.dom _ _ hθ).1, (hP.dom _ _ ha).1, (hP.dom _ _ hb).1⟩, hs⟩)
      ((hX _).mpr ⟨l, x, y, z, x', y', z', rfl, hx, hy, hz, hne'⟩)
  have layer : ∀ {l x}, below l (succ K) → (l = K → W.lt x θ) →
      (below l K ∨ (l = K ∧ W.lt x θ)) := by
    intro l x hl hK
    rcases (Z2BM4.DiagramColumns.below_succ hM l K).mp hl with h | rfl
    · exact .inl h
    · exact .inr ⟨rfl, hK rfl⟩
  -- the order of the coordinates corresponds
  have ord : ∀ {x y x' y'}, column P x x' → column P y y' →
      ((x = y ∨ W.lt x y) ↔ (x' = y' ∨ W'.lt x' y')) := by
    intro x y x' y' hx hy
    obtain ⟨he, hl⟩ := hP.iso x x' y y' hx hy
    exact or_congr he hl
  apply hfail
  show RH U K θ a b ↔ RH U' K θ' a' b'
  rw [hU K θ a b, hU' K θ' a' b']
  obtain ⟨-, hlab⟩ := hP.iso a a' b b' ha hb
  constructor
  · rintro ⟨hθa, hab, hr⟩
    refine ⟨(ord hθ ha).mp hθa, hlab.mp hab, fun size al cut nl F' hok hpar' hsat' => ?_⟩
    -- pull the parameters back along `P`
    obtain ⟨F, hF⟩ := exists_comp hM Q F' cut
    have hFf : Supply.Func F := by
      intro i v₁ v₂ h1 h2
      obtain ⟨-, w₁, hw₁, hq₁⟩ := (hF i v₁).mp h1
      obtain ⟨-, w₂, hw₂, hq₂⟩ := (hF i v₂).mp h2
      exact ((hQi.iso w₁ v₁ w₂ v₂ hq₁ hq₂).1).mp (hpar'.1 i w₁ w₂ hw₁ hw₂)
    have hF'F : ∀ i, below i cut → ∀ v', Val F' i v' → ∃ v, Val F i v ∧ column Q v' v := by
      intro i hi v' hv'
      obtain ⟨w, hw, hwa⟩ := hpar'.2.1 i hi
      obtain rfl := hpar'.1 i v' w hv' hw
      obtain ⟨v, hv⟩ := hQi.downL a' a v' ((hQ a a').mpr ha) hwa
      exact ⟨v, (hF i v).mpr ⟨hi, v', hv', hv⟩, hv⟩
    have hFF' : ∀ i, below i cut → ∀ v, Val F i v → ∃ v', Val F' i v' ∧ column P v v' := by
      intro i hi v hv
      obtain ⟨-, v', hv', hq⟩ := (hF i v).mp hv
      exact ⟨v', hv', (hQ v v').mp hq⟩
    have hθQ := (hQ θ θ').mpr hθ
    have haQ := (hQ a a').mpr ha
    have hbQ := (hQ b b').mpr hb
    have hpar : Params W F θ a cut K nl := params_along hM hQi hθQ haQ hok hpar' hFf hF'F
    -- the query at `b` in `W`
    have hsat : Sat W U b size al cut nl F := by
      refine sat_along hM hQi hbQ hok hpar' hFf hF'F (fun l x' y' z' x y z _ _ hz hx hy hzz h => ?_)
        (fun l x' y' x y _ _ hl hK hx hy h => ?_) hsat'
      · have hx' := (hQ x x').mp hx
        have hy' := (hQ y y').mp hy
        have hz' := (hQ z z').mp hzz
        exact (below_ok l x y z x' y' z' hx' hy' hz'
          (.inl (((hQi.iso z' z b' b hzz hbQ).2).mp hz))).mpr h
      · have hx' := (hQ x x').mp hx
        have hy' := (hQ y y').mp hy
        have hK' : l = K → W.lt x θ := fun e => ((hQi.iso x' x θ' θ hx hθQ).2).mp (hK e)
        exact (below_ok l x y b x' y' b' hx' hy' hb (.inr ⟨rfl, layer hl hK'⟩)).mpr h
    have hsa := hr size al cut nl F hok hpar hsat
    -- push the answer at `a` forward along `P`
    refine sat_along hM hP ha hok hpar hpar'.1 hFF' (fun l x y z x' y' z' _ _ hz hx hy hzz h => ?_)
      (fun l x y x' y' _ _ hl hK hx hy h => ?_) hsa
    · exact (below_ok l x y z x' y' z' hx hy hzz (.inl (wo.trans hz hab))).mp h
    · exact (below_ok l x y a x' y' a' hx hy ha (.inl hab)).mp h
  · rintro ⟨hθa', hab', hr'⟩
    refine ⟨(ord hθ ha).mpr hθa', hlab.mpr hab', fun size al cut nl F hok hpar hsat => ?_⟩
    -- push the parameters forward along `P`
    obtain ⟨F', hF'⟩ := exists_comp hM P F cut
    have hF'f : Supply.Func F' := by
      intro i v₁ v₂ h1 h2
      obtain ⟨-, w₁, hw₁, hp₁⟩ := (hF' i v₁).mp h1
      obtain ⟨-, w₂, hw₂, hp₂⟩ := (hF' i v₂).mp h2
      exact ((hP.iso w₁ v₁ w₂ v₂ hp₁ hp₂).1).mp (hpar.1 i w₁ w₂ hw₁ hw₂)
    have hFF' : ∀ i, below i cut → ∀ v, Val F i v → ∃ v', Val F' i v' ∧ column P v v' := by
      intro i hi v hv
      obtain ⟨w, hw, hwa⟩ := hpar.2.1 i hi
      obtain rfl := hpar.1 i v w hv hw
      obtain ⟨v', hv'⟩ := hP.downL a a' v ha hwa
      exact ⟨v', (hF' i v').mpr ⟨hi, v, hv, hv'⟩, hv'⟩
    have hF'F : ∀ i, below i cut → ∀ v', Val F' i v' → ∃ v, Val F i v ∧ column Q v' v := by
      intro i hi v' hv'
      obtain ⟨-, v, hv, hp⟩ := (hF' i v').mp hv'
      exact ⟨v, hv, (hQ v v').mpr hp⟩
    have hθQ := (hQ θ θ').mpr hθ
    have haQ := (hQ a a').mpr ha
    have hpar' : Params W' F' θ' a' cut K nl := params_along hM hP hθ ha hok hpar hF'f hFF'
    have hsat' : Sat W' U' b' size al cut nl F' := by
      refine sat_along hM hP hb hok hpar hF'f hFF' (fun l x y z x' y' z' _ _ hz hx hy hzz h => ?_)
        (fun l x y x' y' _ _ hl hK hx hy h => ?_) hsat
      · exact (below_ok l x y z x' y' z' hx hy hzz (.inl hz)).mp h
      · exact (below_ok l x y b x' y' b' hx hy hb (.inr ⟨rfl, layer hl hK⟩)).mp h
    have hsa' := hr' size al cut nl F' hok hpar' hsat'
    refine sat_along hM hQi haQ hok hpar' hpar.1 hF'F
      (fun l x' y' z' x y z _ _ hz hx hy hzz h => ?_) (fun l x' y' x y _ _ hl hK hx hy h => ?_) hsa'
    · have hx' := (hQ x x').mp hx
      have hy' := (hQ y y').mp hy
      have hz' := (hQ z z').mp hzz
      have hza : W.lt z a := ((hQi.iso z' z a' a hzz haQ).2).mp hz
      exact (below_ok l x y z x' y' z' hx' hy' hz' (.inl (wo.trans hza (hlab.mpr hab')))).mpr h
    · have hx' := (hQ x x').mp hx
      have hy' := (hQ y y').mp hy
      exact (below_ok l x y a x' y' a' hx' hy' ha (.inl (hlab.mpr hab'))).mpr h

end Lemmas

end OneYBounds.Transport
