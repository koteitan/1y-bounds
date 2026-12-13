import OneYBounds.Recursion
import OneYBounds.Form

/-!
# The keys of the recursion for `R`

`R(k, η, a, b)` is defined by recursion on its key `(k, (η, (a, b)))`, ordered
lexicographically by `(b, k, η)` (1y-wo-por, notes/01-design.md §3.4). For a
well-order code `W` of a model of `Z2`, `KeyCode W` is a code whose field is the
keys with `η, a, b` in the field of `W` and whose order is this lexicographic
order. Keys with the same `(b, k, η)` and different `a` are incomparable.

The order is transitive, irreflexive and internally well-founded (`minimum`):
a set of keys has a least `b`, then a least `k`, then a least `η`.
-/

namespace OneYBounds.Keys

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form
open Z2BM4.DiagramColumns (Num Real below member pair)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder)

/-! ## Formulas; set variables are given by their indices -/

/-- The term of the key `(k, (η, (a, b)))`. -/
abbrev keyT (k η a b : Tm) : Tm := pr k (pr η (pr a b))

/-- `x < y` in the code with field `F` and order `O`. -/
def wltF (F O : Nat) (x y : Tm) : Fm := .and (.mem x F) (.and (.mem y F) (.mem (pr x y) O))

/-- `(b, k, η) < (b', k', η')` lexicographically. -/
def stepF (F O : Nat) (k η b k' η' b' : Tm) : Fm :=
  .or (wltF F O b b') (.and (.eq b b') (.or (.lt k k') (.and (.eq k k') (wltF F O η η'))))

/-- The element (variable `0`) is a key with `η, a, b` in `F`. -/
def inKeysF (F : Nat) : Fm :=
  .ex (.ex (.ex (.ex (.and (.eq (.var 4) (keyT (.var 3) (.var 2) (.var 1) (.var 0)))
    (.and (.mem (.var 2) F) (.and (.mem (.var 1) F) (.mem (.var 0) F)))))))

/-- The element (variable `0`) is a pair of keys in the lexicographic order. -/
def ordF (F O : Nat) : Fm :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.and
    (.eq (.var 8) (pr (keyT (.var 7) (.var 6) (.var 5) (.var 4))
      (keyT (.var 3) (.var 2) (.var 1) (.var 0))))
    (stepF F O (.var 7) (.var 6) (.var 4) (.var 3) (.var 2) (.var 0))))))))))

/-- The element `b` (variable `0`) is the last coordinate of a key in `P` with
coordinates in `F`. -/
def bsetF (P F : Nat) : Fm :=
  .ex (.ex (.ex (.and (.mem (keyT (.var 2) (.var 1) (.var 0) (.var 3)) P)
    (.and (.mem (.var 1) F) (.and (.mem (.var 0) F) (.mem (.var 3) F))))))

/-- The element `k` (variable `0`) is the layer of a key in `P` with last
coordinate `b₀` (variable `1`). -/
def ksetF (P F : Nat) : Fm :=
  .ex (.ex (.and (.mem (keyT (.var 2) (.var 1) (.var 0) (.var 3)) P)
    (.and (.mem (.var 1) F) (.and (.mem (.var 0) F) (.mem (.var 3) F)))))

/-- The element `η` (variable `0`) is the index of a key in `P` with layer `k₀`
(variable `1`) and last coordinate `b₀` (variable `2`). -/
def esetF (P F : Nat) : Fm :=
  .ex (.and (.mem (keyT (.var 2) (.var 1) (.var 0) (.var 3)) P)
    (.and (.mem (.var 1) F) (.and (.mem (.var 0) F) (.mem (.var 3) F))))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- The key of `R(k, η, a, b)`. -/
def key (k η a b : Num M) : Num M := pair k (pair η (pair a b))

/-- `t` is a key with `η, a, b` in the field of `W`. -/
def InKeys (W : Code M) (t : Num M) : Prop :=
  ∃ k η a b, t = key k η a b ∧ member η W.field ∧ member a W.field ∧ member b W.field

/-- `(b, k, η) < (b', k', η')` lexicographically. -/
def Step (W : Code M) (k η b k' η' b' : Num M) : Prop :=
  W.lt b b' ∨ (b = b' ∧ (below k k' ∨ (k = k' ∧ W.lt η η')))

/-- `x` is a pair of keys in the lexicographic order. -/
def OrdSet (W : Code M) (x : Num M) : Prop :=
  ∃ k η a b k' η' a' b', x = pair (key k η a b) (key k' η' a' b') ∧ Step W k η b k' η' b'

/-- A code of the keys of `W` in the lexicographic order. -/
structure KeyCode (W : Code M) where
  code : Code M
  field_iff : ∀ t, member t code.field ↔ InKeys W t
  order_iff : ∀ x, member x code.order ↔ OrdSet W x

/-- The sets of field and order of `W` as set variables `0` and `1`. -/
def wμ (W : Code M) : Nat → Real M := push W.field (fun _ => W.order)

variable {ν : Nat → Num M} {μ : Nat → Real M}

theorem holds_wltF (F O : Nat) (x y : Tm) :
    (wltF F O x y).holds ν μ ↔ (Code.mk (μ F) (μ O)).lt (x.val ν) (y.val ν) := Iff.rfl

theorem holds_stepF (F O : Nat) (k η b k' η' b' : Tm) :
    (stepF F O k η b k' η' b').holds ν μ ↔
      Step (Code.mk (μ F) (μ O)) (k.val ν) (η.val ν) (b.val ν) (k'.val ν) (η'.val ν) (b'.val ν) :=
  Iff.rfl

theorem holds_inKeysF (F : Nat) :
    (inKeysF F).holds ν μ ↔ InKeys (Code.mk (μ F) (μ F)) (ν 0) := by
  simp only [inKeysF, Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ, InKeys, key]

theorem holds_ordF (F O : Nat) :
    (ordF F O).holds ν μ ↔ OrdSet (Code.mk (μ F) (μ O)) (ν 0) := by
  simp only [ordF, Fm.holds, holds_stepF, Arith.Tm.val, Arith.push_zero, Arith.push_succ, OrdSet,
    key]

theorem holds_bsetF (P F : Nat) :
    (bsetF P F).holds ν μ ↔ ∃ k η a, member (key k η a (ν 0)) (μ P) ∧ member η (μ F) ∧
      member a (μ F) ∧ member (ν 0) (μ F) := by
  simp only [bsetF, Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ, key]

theorem holds_ksetF (P F : Nat) :
    (ksetF P F).holds ν μ ↔ ∃ η a, member (key (ν 0) η a (ν 1)) (μ P) ∧ member η (μ F) ∧
      member a (μ F) ∧ member (ν 1) (μ F) := by
  simp only [ksetF, Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ, key]

theorem holds_esetF (P F : Nat) :
    (esetF P F).holds ν μ ↔ ∃ a, member (key (ν 1) (ν 0) a (ν 2)) (μ P) ∧ member (ν 0) (μ F) ∧
      member a (μ F) ∧ member (ν 2) (μ F) := by
  simp only [esetF, Fm.holds, Arith.Tm.val, Arith.push_zero, Arith.push_succ, key]

end Meaning

/-! ## The key code -/

section Code

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

theorem key_inj {k η a b k' η' a' b' : Num M} (h : key k η a b = key k' η' a' b') :
    k = k' ∧ η = η' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := Z2BM4.DiagramPairing.injective hM h
  obtain ⟨h3, h4⟩ := Z2BM4.DiagramPairing.injective hM h2
  obtain ⟨h5, h6⟩ := Z2BM4.DiagramPairing.injective hM h4
  exact ⟨h1, h3, h5, h6⟩

/-- Every well-order code has a key code. -/
theorem keyCode (W : Code M) : Nonempty (KeyCode W) := by
  obtain ⟨Kf, hKf⟩ := Arith.setOf hM (inKeysF 0) (fun _ => Z2BM4.DiagramColumns.zero M) (wμ W)
    (InKeys W) (fun x => holds_inKeysF 0)
  obtain ⟨Ko, hKo⟩ := Arith.setOf hM (ordF 0 1) (fun _ => Z2BM4.DiagramColumns.zero M) (wμ W)
    (OrdSet W) (fun x => holds_ordF 0 1)
  exact ⟨⟨⟨Kf, Ko⟩, hKf, hKo⟩⟩

variable {W : Code M} (C : KeyCode W)

theorem lt_iff (t t' : Num M) :
    C.code.lt t t' ↔ InKeys W t ∧ InKeys W t' ∧ ∃ k η a b k' η' a' b',
      t = key k η a b ∧ t' = key k' η' a' b' ∧ Step W k η b k' η' b' := by
  unfold Code.lt Z2BM4.DiagramColumns.column
  rw [C.field_iff, C.field_iff, C.order_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨k, η, a, b, k', η', a', b', h, hs⟩
    obtain ⟨h1, h2⟩ := Z2BM4.DiagramPairing.injective hM h
    exact ⟨k, η, a, b, k', η', a', b', h1, h2, hs⟩
  · rintro ⟨k, η, a, b, k', η', a', b', h1, h2, hs⟩
    exact ⟨k, η, a, b, k', η', a', b', by rw [h1, h2], hs⟩

theorem lt_key {k η a b k' η' a' b' : Num M} :
    C.code.lt (key k η a b) (key k' η' a' b') ↔
      (member η W.field ∧ member a W.field ∧ member b W.field) ∧
      (member η' W.field ∧ member a' W.field ∧ member b' W.field) ∧ Step W k η b k' η' b' := by
  rw [lt_iff hM C]
  constructor
  · rintro ⟨⟨k1, η1, a1, b1, h1, f1⟩, ⟨k2, η2, a2, b2, h2, f2⟩, k3, η3, a3, b3, k4, η4, a4, b4,
      h3, h4, hs⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h4
    exact ⟨f1, f2, hs⟩
  · rintro ⟨f1, f2, hs⟩
    exact ⟨⟨k, η, a, b, rfl, f1⟩, ⟨k', η', a', b', rfl, f2⟩, k, η, a, b, k', η', a', b', rfl, rfl, hs⟩

variable (wo : IsWellOrder W)
include wo

theorem irrefl (t : Num M) : ¬ C.code.lt t t := by
  intro h
  obtain ⟨-, -, k, η, a, b, k', η', a', b', h1, h2, hs⟩ := (lt_iff hM C t t).mp h
  rw [h1] at h2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h2
  rcases hs with hb | ⟨-, hk | ⟨-, he⟩⟩
  · exact wo.irrefl _ hb
  · exact Z2BM4.DiagramPairing.below_irrefl hM _ hk
  · exact wo.irrefl _ he

theorem trans {x y z : Num M} (hxy : C.code.lt x y) (hyz : C.code.lt y z) : C.code.lt x z := by
  obtain ⟨fx, -, k, η, a, b, k', η', a', b', h1, h2, s1⟩ := (lt_iff hM C x y).mp hxy
  obtain ⟨-, fz, k2, η2, a2, b2, k'', η'', a'', b'', h3, h4, s2⟩ := (lt_iff hM C y z).mp hyz
  rw [h2] at h3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h3
  refine (lt_iff hM C x z).mpr ⟨fx, fz, k, η, a, b, k'', η'', a'', b'', h1, h4, ?_⟩
  rcases s1 with hb | ⟨rfl, hk⟩
  · rcases s2 with hb' | ⟨rfl, -⟩
    · exact .inl (wo.trans hb hb')
    · exact .inl hb
  · rcases s2 with hb' | ⟨rfl, hk'⟩
    · exact .inl hb'
    · refine .inr ⟨rfl, ?_⟩
      rcases hk with hk | ⟨rfl, he⟩
      · rcases hk' with hk' | ⟨rfl, -⟩
        · exact .inl (Z2BM4.DiagramPairing.below_trans hM hk hk')
        · exact .inl hk
      · rcases hk' with hk' | ⟨rfl, he'⟩
        · exact .inl hk'
        · exact .inr ⟨rfl, wo.trans he he'⟩

/-- A set that meets the keys has a least key: least `b`, then least `k`, then
least `η`. -/
theorem minimum : Minimum C.code := by
  intro P ⟨t, ht, htP⟩
  obtain ⟨k1, η1, a1, b1, rfl, f1, f2, f3⟩ := (C.field_iff _).mp ht
  let μ : Nat → Real M := push P (wμ W)
  -- the least last coordinate
  obtain ⟨B, hB⟩ := Arith.setOf hM (bsetF 0 1) (fun _ => Z2BM4.DiagramColumns.zero M) μ
    (fun b => ∃ k η a, member (key k η a b) P ∧ member η W.field ∧ member a W.field ∧
      member b W.field) (fun x => holds_bsetF 0 1)
  obtain ⟨b0, fb0, hb0, lb0⟩ := wo.minimum B ⟨b1, f3, (hB b1).mpr ⟨k1, η1, a1, htP, f1, f2, f3⟩⟩
  obtain ⟨k2, η2, a2, hP2, g2, g2', -⟩ := (hB b0).mp hb0
  -- the least layer
  obtain ⟨K, hK⟩ := Arith.setOf hM (ksetF 0 1) (push b0 fun _ => b0) μ
    (fun k => ∃ η a, member (key k η a b0) P ∧ member η W.field ∧ member a W.field ∧
      member b0 W.field) (fun x => holds_ksetF 0 1)
  obtain ⟨k0, hk0, lk0⟩ := Z2BM4.DiagramRecursion.numberMinimum hM K
    ⟨k2, (hK k2).mpr ⟨η2, a2, hP2, g2, g2', fb0⟩⟩
  obtain ⟨η3, a3, hP3, f4, f5, f6⟩ := (hK k0).mp hk0
  -- the least index
  obtain ⟨E, hE⟩ := Arith.setOf hM (esetF 0 1) (push k0 (push b0 fun _ => b0)) μ
    (fun η => ∃ a, member (key k0 η a b0) P ∧ member η W.field ∧ member a W.field ∧
      member b0 W.field) (fun x => holds_esetF 0 1)
  obtain ⟨η0, fη0, hη0, lη0⟩ := wo.minimum E ⟨η3, f4, (hE η3).mpr ⟨a3, hP3, f4, f5, f6⟩⟩
  obtain ⟨a0, hP0, -, fa0, -⟩ := (hE η0).mp hη0
  refine ⟨key k0 η0 a0 b0, (C.field_iff _).mpr ⟨k0, η0, a0, b0, rfl, fη0, fa0, fb0⟩, hP0, ?_⟩
  intro r hr hrP
  obtain ⟨⟨k, η, a, b, rfl, g1, g2, g3⟩, -, k', η', a', b', k'', η'', a'', b'', h1, h2, hs⟩ :=
    (lt_iff hM C r (key k0 η0 a0 b0)).mp hr
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h2
  rcases hs with hb | ⟨rfl, hk | ⟨rfl, he⟩⟩
  · exact lb0 b hb ((hB b).mpr ⟨k, η, a, hrP, g1, g2, g3⟩)
  · exact lk0 k hk ((hK k).mpr ⟨η, a, hrP, g1, g2, g3⟩)
  · exact lη0 η he ((hE η).mpr ⟨a, hrP, g1, g2, g3⟩)

end Code

end OneYBounds.Keys
