import OneYBounds.Keys
import OneYBounds.Sound

/-!
# The rule of the relation `R` along a well-order code

For a well-order code `W` of a model of `Z2` and a set `H` of keys (the history),
`Rule W H K θ a b` is one step of the recursion that defines `R(K, θ, a, b)`:
`θ ≤ a < b`, and every query of layer `K` whose named parameters lie below `θ`
and whose parameters lie below `a` reflects from height `b` to height `a`.

A query is a diagram `(size, al)` with a cut `cut` and needs `nl` toward the top
(`DiagOK`, as in `Supply.Reflection`). It holds at height `γ` with parameters `F`
(`Sat`) when some function `G` extends `F` below `cut`, has all its values below
`γ`, is increasing, satisfies the atoms of `al` in `H`, and satisfies the needs
of `nl` with top `γ` in `H`. These are positive Σ₁ formulas of the structures of
1y-wo-por (notes/01-design.md §3.3); only the direction from `b` down to `a` is
required. This is what finite reflection (S3) and the chain (S4) use.

The rule reads `H` only at keys below the key `(K, θ, a, b)` (`local`), so the
recursion of `Arith.recursion` applies.
-/

namespace OneYBounds.Resemble

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply SoundForm Keys
open Z2BM4.DiagramColumns (Num Real below member pair succ)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder)

/-! ## Formulas; set variables are given by their indices -/

/-- `G` agrees with `F` below `cut`. -/
def agreeF (F G : Nat) (cut : Tm) : Fm :=
  .ball cut (.all (.imp (valF F (.var 1) (.var 0)) (valF G (.var 1) (.var 0))))

/-- The values of `G` below `size` lie below `γ`. -/
def belowF (G Wf Wo : Nat) (γ size : Tm) : Fm :=
  .ball size (.ex (.and (valF G (.var 1) (.var 0)) (wltF Wf Wo (.var 0) (Tm.liftN 2 γ))))

/-- `G` is increasing below `size`. -/
def incF (G Wf Wo : Nat) (size : Tm) : Fm :=
  .ball size (.ball (.var 0) (.ex (.ex (.and (valF G (.var 2) (.var 1))
    (.and (valF G (.var 3) (.var 0)) (wltF Wf Wo (.var 1) (.var 0)))))))

/-- The atoms of `al` hold for `G` in `H`. -/
def atomsF (H G : Nat) (al : Tm) : Fm :=
  allAt al (dec4 (.var 0) (.ex (.ex (.ex (.and (valF G (.var 5) (.var 2))
    (.and (valF G (.var 4) (.var 1)) (.and (valF G (.var 3) (.var 0))
      (.mem (keyT (.var 6) (.var 2) (.var 1) (.var 0)) H))))))))

/-- The needs of `nl` hold for `G` in `H` with top `γ`. -/
def needsF (H G : Nat) (γ nl : Tm) : Fm :=
  allAt nl (dec3 (.var 0) (.ex (.ex (.and (valF G (.var 3) (.var 1))
    (.and (valF G (.var 2) (.var 0)) (.mem (keyT (.var 4) (.var 1) (.var 0) (Tm.liftN 8 γ)) H))))))

/-- The query `(size, al, cut, nl)` holds at height `γ` with parameters `F`. -/
def satF (H Wf Wo F : Nat) (γ size al cut nl : Tm) : Fm :=
  .exS (.and (funcF 0) (.and (agreeF (F + 1) 0 cut) (.and (belowF 0 (Wf + 1) (Wo + 1) γ size)
    (.and (incF 0 (Wf + 1) (Wo + 1) size) (.and (atomsF (H + 1) 0 al) (needsF (H + 1) 0 γ nl))))))

/-- The needs of layer `K` have their roots below `θ` under `F`. -/
def namedF (Wf Wo F : Nat) (θ K nl : Tm) : Fm :=
  allAt nl (dec3 (.var 0) (.imp (.eq (.var 2) (Tm.liftN 6 K))
    (.ex (.and (valF F (.var 2) (.var 0)) (wltF Wf Wo (.var 0) (Tm.liftN 7 θ))))))

/-- `F` is a function with values below `a` below `cut`, and the named roots
lie below `θ`. -/
def paramsF (Wf Wo F : Nat) (θ a cut K nl : Tm) : Fm :=
  .and (funcF F) (.and (belowF F Wf Wo a cut) (namedF Wf Wo F θ K nl))

/-- The query data are well formed (`Supply.DiagOK`). -/
def diagOKF (size al cut K nl : Tm) : Fm :=
  .and (.lt cut size) (.and (allAt al (atomValid (.var 0) (Tm.liftN 3 size)))
    (allAt nl (needValid (.var 0) (Tm.liftN 3 size) (Tm.liftN 3 cut) (Tm.liftN 3 K))))

/-- The element (variable `0`) is a key `(K, θ, a, b)` whose rule holds. -/
def ruleF (H Wf Wo : Nat) : Fm :=
  .ex (.ex (.ex (.ex (.and (.eq (.var 4) (keyT (.var 3) (.var 2) (.var 1) (.var 0)))
    (.and (.or (.eq (.var 2) (.var 1)) (wltF Wf Wo (.var 2) (.var 1)))
    (.and (wltF Wf Wo (.var 1) (.var 0))
    (.all (.all (.all (.all (.allS (.imp (diagOKF (.var 3) (.var 2) (.var 1) (.var 7) (.var 0))
      (.imp (paramsF (Wf + 1) (Wo + 1) 0 (.var 6) (.var 5) (.var 1) (.var 7) (.var 0))
        (.imp (satF (H + 1) (Wf + 1) (Wo + 1) 0 (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
          (satF (H + 1) (Wf + 1) (Wo + 1) 0 (.var 5) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- `R(k, η, a, b)` read in the history `H`. -/
def RH (H : Real M) (k η a b : Num M) : Prop := member (key k η a b) H

/-- `G` agrees with `F` below `cut`. -/
def Agree (F G : Real M) (cut : Num M) : Prop :=
  ∀ i, below i cut → ∀ v, Val F i v → Val G i v

/-- The values of `G` below `size` lie below `γ`. -/
def Below (W : Code M) (G : Real M) (γ size : Num M) : Prop :=
  ∀ i, below i size → ∃ v, Val G i v ∧ W.lt v γ

/-- `G` is increasing below `size`. -/
def Inc (W : Code M) (G : Real M) (size : Num M) : Prop :=
  ∀ j, below j size → ∀ i, below i j → ∃ a b, Val G i a ∧ Val G j b ∧ W.lt a b

/-- The atoms of `al` hold for `G` in `H`. -/
def Atoms (H G : Real M) (al : Num M) : Prop :=
  ∃ n, Len al n ∧ ∀ idx, below idx n → ∃ e, At al idx e ∧ ∃ l r p c,
    e = pair l (pair r (pair p c)) ∧ ∃ a b cc, Val G r a ∧ Val G p b ∧ Val G c cc ∧ RH H l a b cc

/-- The needs of `nl` hold for `G` in `H` with top `γ`. -/
def Needs (H G : Real M) (γ nl : Num M) : Prop :=
  ∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p,
    d = pair l (pair r p) ∧ ∃ wr wp, Val G r wr ∧ Val G p wp ∧ RH H l wr wp γ

/-- The query `(size, al, cut, nl)` holds at height `γ` with parameters `F`. -/
def Sat (W : Code M) (H : Real M) (γ size al cut nl : Num M) (F : Real M) : Prop :=
  ∃ G, Supply.Func G ∧ Agree F G cut ∧ Below W G γ size ∧ Inc W G size ∧ Atoms H G al ∧
    Needs H G γ nl

/-- The needs of layer `K` have their roots below `θ` under `F`. -/
def Named (W : Code M) (F : Real M) (θ K nl : Num M) : Prop :=
  ∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p,
    d = pair l (pair r p) ∧ (l = K → ∃ v, Val F r v ∧ W.lt v θ)

/-- The parameters of a query below `a` with named roots below `θ`. -/
def Params (W : Code M) (F : Real M) (θ a cut K nl : Num M) : Prop :=
  Supply.Func F ∧ Below W F a cut ∧ Named W F θ K nl

/-- One step of the recursion for `R(K, θ, a, b)`. -/
def Rule (W : Code M) (H : Real M) (K θ a b : Num M) : Prop :=
  (θ = a ∨ W.lt θ a) ∧ W.lt a b ∧
    ∀ size al cut nl, ∀ F, DiagOK size al cut K nl → Params W F θ a cut K nl →
      Sat W H b size al cut nl F → Sat W H a size al cut nl F

/-- The rule at a key. -/
def KeyRule (W : Code M) (t : Num M) (H : Real M) : Prop :=
  ∃ K θ a b, t = key K θ a b ∧ Rule W H K θ a b

variable {ν : Nat → Num M} {μ : Nat → Real M}

theorem holds_agreeF (F G : Nat) (cut : Tm) :
    (agreeF F G cut).holds ν μ ↔ Agree (μ F) (μ G) (cut.val ν) := Iff.rfl

theorem holds_belowF (G Wf Wo : Nat) (γ size : Tm) :
    (belowF G Wf Wo γ size).holds ν μ ↔ Below (Code.mk (μ Wf) (μ Wo)) (μ G) (γ.val ν) (size.val ν) := by
  simp only [belowF, Fm.holds, holds_valF, holds_wltF, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, Arith.push_zero, Arith.push_succ, Below]

theorem holds_incF (G Wf Wo : Nat) (size : Tm) :
    (incF G Wf Wo size).holds ν μ ↔ Inc (Code.mk (μ Wf) (μ Wo)) (μ G) (size.val ν) := by
  simp only [incF, Fm.holds, holds_valF, holds_wltF, Arith.Tm.val, Arith.push_zero,
    Arith.push_succ, Inc]

theorem holds_namedF (hM : Theory.Models M Z2) (Wf Wo F : Nat) (θ K nl : Tm) :
    (namedF Wf Wo F θ K nl).holds ν μ ↔
      Named (Code.mk (μ Wf) (μ Wo)) (μ F) (θ.val ν) (K.val ν) (nl.val ν) := by
  simp only [namedF, Fm.holds, holds_allAt hM, holds_dec3 hM, holds_valF, holds_wltF,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, Arith.push_zero, Arith.push_succ, Named]

theorem holds_atomsF (hM : Theory.Models M Z2) (H G : Nat) (al : Tm) :
    (atomsF H G al).holds ν μ ↔ Atoms (μ H) (μ G) (al.val ν) := by
  simp only [atomsF, Fm.holds, holds_allAt hM, holds_dec4 hM, holds_valF, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, Atoms, RH, key]

theorem holds_needsF (hM : Theory.Models M Z2) (H G : Nat) (γ nl : Tm) :
    (needsF H G γ nl).holds ν μ ↔ Needs (μ H) (μ G) (γ.val ν) (nl.val ν) := by
  simp only [needsF, Fm.holds, holds_allAt hM, holds_dec3 hM, holds_valF, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.Tm.val, Arith.push_zero, Arith.push_succ, Needs, RH, key]

theorem holds_satF (hM : Theory.Models M Z2) (H Wf Wo F : Nat) (γ size al cut nl : Tm) :
    (satF H Wf Wo F γ size al cut nl).holds ν μ ↔
      Sat (Code.mk (μ Wf) (μ Wo)) (μ H) (γ.val ν) (size.val ν) (al.val ν) (cut.val ν) (nl.val ν)
        (μ F) := by
  simp only [satF, Fm.holds, holds_funcF, holds_agreeF, holds_belowF, holds_incF,
    holds_atomsF hM, holds_needsF hM, Arith.push_zero, Arith.push_succ, Sat]

theorem holds_paramsF (hM : Theory.Models M Z2) (Wf Wo F : Nat) (θ a cut K nl : Tm) :
    (paramsF Wf Wo F θ a cut K nl).holds ν μ ↔
      Params (Code.mk (μ Wf) (μ Wo)) (μ F) (θ.val ν) (a.val ν) (cut.val ν) (K.val ν) (nl.val ν) := by
  simp only [paramsF, Fm.holds, holds_funcF, holds_belowF, holds_namedF hM, Params]

theorem holds_diagOKF (hM : Theory.Models M Z2) (size al cut K nl : Tm) :
    (diagOKF size al cut K nl).holds ν μ ↔
      DiagOK (size.val ν) (al.val ν) (cut.val ν) (K.val ν) (nl.val ν) := by
  simp only [diagOKF, Fm.holds, holds_allAt hM, holds_atomValid hM, holds_needValid hM,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, Arith.push_zero, DiagOK]

theorem holds_ruleF (hM : Theory.Models M Z2) (H Wf Wo : Nat) :
    (ruleF H Wf Wo).holds ν μ ↔ KeyRule (Code.mk (μ Wf) (μ Wo)) (ν 0) (μ H) := by
  simp only [ruleF, Fm.holds, holds_wltF, holds_diagOKF hM, holds_paramsF hM, holds_satF hM,
    Arith.Tm.val, Arith.push_zero, Arith.push_succ, KeyRule, Rule, key]

end Meaning

/-! ## The rule reads the history only below its key -/

section Local

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

/-- A query whose atoms and needs read `H` and `H'` alike holds in `H'` when it
holds in `H`. The atoms and needs only read values below `γ`; a need of layer
`K` has its root below `θ`. -/
theorem sat_transfer {W : Code M} {H H' : Real M} {γ size al cut nl K θ a : Num M} {F : Real M}
    (hok : DiagOK size al cut K nl) (hpar : Params W F θ a cut K nl)
    (hat : ∀ l x y z, W.lt x γ → W.lt y γ → W.lt z γ → RH H l x y z → RH H' l x y z)
    (hnd : ∀ l x y, W.lt x γ → W.lt y γ → below l (succ K) → (l = K → W.lt x θ) →
      RH H l x y γ → RH H' l x y γ) :
    Sat W H γ size al cut nl F → Sat W H' γ size al cut nl F := by
  rintro ⟨G, hf, hag, hbl, hinc, ⟨n, hn, hats⟩, ⟨m, hm, hnds⟩⟩
  obtain ⟨-, ⟨n0, hn0, hav⟩, ⟨m0, hm0, hnv⟩⟩ := hok
  obtain rfl := len_unique hM hn hn0
  obtain rfl := len_unique hM hm hm0
  -- the value of `G` at a column below `size`
  have val : ∀ i v, below i size → Val G i v → W.lt v γ := by
    intro i v hi hv
    obtain ⟨w, hw, hlt⟩ := hbl i hi
    rw [hf i v w hv hw]; exact hlt
  refine ⟨G, hf, hag, hbl, hinc, ⟨n, hn, fun idx hi => ?_⟩, ⟨m, hm, fun idx hi => ?_⟩⟩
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
      hnd l x y (val r x hrs hx) (val p y hps hy) hlK named hR⟩

variable {W : Code M} (C : KeyCode W) (wo : IsWellOrder W)

omit hM in
theorem field_left {x y : Num M} (h : W.lt x y) : member x W.field := h.1

omit hM in
theorem field_right {x y : Num M} (h : W.lt x y) : member y W.field := h.2.1

include wo in
/-- The rule reads the history only below its key. -/
theorem keyRule_local : Z2BM4.DiagramRecursion.Local C.code (KeyRule W) := by
  intro t ht H H' hHH'
  obtain ⟨K, θ, a, b, rfl, fθ, fa, fb⟩ := (C.field_iff _).mp ht
  -- the keys below `(K, θ, a, b)` read alike
  have below_key : ∀ l x y z, member x W.field → member y W.field → member z W.field →
      Step W l x z K θ b → (RH H l x y z ↔ RH H' l x y z) := by
    intro l x y z fx fy fz hs
    exact hHH' _ ((lt_key hM C).mpr ⟨⟨fx, fy, fz⟩, ⟨fθ, fa, fb⟩, hs⟩)
  -- one rule, at the key `(K, θ, a, b)`, for two histories
  have rule_iff : ∀ {H₁ H₂ : Real M}, (∀ l x y z, member x W.field → member y W.field →
      member z W.field → Step W l x z K θ b → (RH H₁ l x y z ↔ RH H₂ l x y z)) →
      Rule W H₁ K θ a b → Rule W H₂ K θ a b := by
    intro H₁ H₂ hb ⟨hθa, hab, hr⟩
    refine ⟨hθa, hab, fun size al cut nl F hok hpar hsat => ?_⟩
    have hb' : Sat W H₁ b size al cut nl F := by
      refine sat_transfer hM hok hpar (fun l x y z hx hy hz h => ?_) (fun l x y hx hy hl hK h => ?_) hsat
      · exact (hb l x y z (field_left hx) (field_left hy) (field_left hz) (.inl hz)).mpr h
      · refine (hb l x y b (field_left hx) (field_left hy) fb (.inr ⟨rfl, ?_⟩)).mpr h
        rcases (Z2BM4.DiagramColumns.below_succ hM l K).mp hl with hl | rfl
        · exact .inl hl
        · exact .inr ⟨rfl, hK rfl⟩
    refine sat_transfer hM hok hpar (fun l x y z hx hy hz h => ?_) (fun l x y hx hy _ _ h => ?_)
      (hr size al cut nl F hok hpar hb')
    · exact (hb l x y z (field_left hx) (field_left hy) (field_left hz) (.inl (wo.trans hz hab))).mp h
    · exact (hb l x y a (field_left hx) (field_left hy) fa (.inl hab)).mp h
  have key_rule : ∀ H₁ : Real M, KeyRule W (key K θ a b) H₁ ↔ Rule W H₁ K θ a b := by
    intro H₁
    constructor
    · rintro ⟨K', θ', a', b', h, hr⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h
      exact hr
    · exact fun hr => ⟨K, θ, a, b, rfl, hr⟩
  rw [key_rule, key_rule]
  exact ⟨rule_iff below_key, rule_iff fun l x y z fx fy fz hs => (below_key l x y z fx fy fz hs).symm⟩

end Local

end OneYBounds.Resemble
