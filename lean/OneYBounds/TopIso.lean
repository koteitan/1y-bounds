import OneYBounds.Top

/-!
# The top predicate does not depend on the code

`stage_iso`: if `X` and `X'` encode `(l, V, a, b)` and `(l, V', a', b')` with
the segments below `a`, `a'` and below `b`, `b'` isomorphic, then the stage
formula holds at `X` exactly when it holds at `X'`, for every class `H`. So the
fixed point `Top` holds a tuple exactly when it holds every re-coding of it
(`mem_iso`), and a stage read up to isomorphism (`TopR`) is a stage of `Top`
(`mem_of_topR`).

The queries move along the isomorphism with `Transport`: parameters are pulled
back, the class witness is unchanged, and the answer at `b` is pushed forward.
-/

namespace OneYBounds.TopIso

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Arith3 (Fm3 inCls Cls)
open Form Check Supply SoundForm Keys Resemble CodeForm Top
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder IsoGraph InitialIso)

/-! ## A partial isomorphism with its top -/

section Piso

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

/-- An isomorphism of the segments below `b` and `b'`, with `b ↦ b'` added, is a
partial isomorphism whose pairs have isomorphic segments. -/
theorem exists_piso {V V' : Code M} (w : IsWellOrder V) (w' : IsWellOrder V') {b b' : Num M}
    (fb : member b V.field) (fb' : member b' V'.field) (ib : InitialIso V b V' b') :
    ∃ P, Transport.PIso V V' P ∧ column P b b' ∧ ∀ x y, column P x y → InitialIso V x V' y := by
  obtain ⟨G, hG⟩ := ib
  obtain ⟨maps, dom, onto, rules⟩ := hG
  let p : Fm := .or (.eq (.var 0) (pr (.var 1) (.var 2))) (.mem (.var 0) 0)
  obtain ⟨P, hP⟩ := Arith.setOf hM p (push b (fun _ => b')) (fun _ => G)
    (fun e => e = pair b b' ∨ member e G)
    (fun e => by simp only [p, Fm.holds, Arith.Tm.val, push_zero, push_succ])
  have col : ∀ x y, column P x y ↔ (x = b ∧ y = b') ∨ column G x y := by
    intro x y
    show member (pair x y) P ↔ _
    rw [hP]
    refine or_congr ⟨fun e => Z2BM4.DiagramPairing.injective hM e, ?_⟩ Iff.rfl
    rintro ⟨rfl, rfl⟩; rfl
  have asymm : ∀ {x}, V.lt x b → ¬ V.lt b x := fun h h' => w.irrefl _ (w.trans h h')
  have asymm' : ∀ {y}, V'.lt y b' → ¬ V'.lt b' y := fun h h' => w'.irrefl _ (w'.trans h h')
  refine ⟨P, ⟨fun x y h => ?_, fun x y z u h1 h2 => ?_, fun x y z h hz => ?_,
    fun x y u h hu => ?_⟩, (col b b').mpr (.inl ⟨rfl, rfl⟩), fun x y h => ?_⟩
  · rcases (col x y).mp h with ⟨rfl, rfl⟩ | h
    · exact ⟨fb, fb'⟩
    · exact ⟨(maps x y h).1.1, (maps x y h).2.1⟩
  · rcases (col x y).mp h1 with ⟨rfl, rfl⟩ | h1 <;> rcases (col z u).mp h2 with ⟨rfl, rfl⟩ | h2
    · exact ⟨iff_of_true rfl rfl, iff_of_false (w.irrefl _) (w'.irrefl _)⟩
    · obtain ⟨hz, hu⟩ := maps z u h2
      exact ⟨iff_of_false (fun e => w.irrefl _ (e ▸ hz)) (fun e => w'.irrefl _ (e ▸ hu)),
        iff_of_false (asymm hz) (asymm' hu)⟩
    · obtain ⟨hx, hy⟩ := maps x y h1
      exact ⟨iff_of_false (fun e => w.irrefl _ (e ▸ hx)) (fun e => w'.irrefl _ (e ▸ hy)),
        iff_of_true hx hy⟩
    · exact rules x y z u h1 h2
  · have hzb : V.lt z b := by
      rcases (col x y).mp h with ⟨rfl, -⟩ | h
      · exact hz
      · exact w.trans hz (maps x y h).1
    obtain ⟨u, hu⟩ := dom z hzb
    exact ⟨u, (col z u).mpr (.inr hu)⟩
  · have hub : V'.lt u b' := by
      rcases (col x y).mp h with ⟨-, rfl⟩ | h
      · exact hu
      · exact w'.trans hu (maps x y h).2
    obtain ⟨z, hz⟩ := onto u hub
    exact ⟨z, (col z u).mpr (.inr hz)⟩
  · rcases (col x y).mp h with ⟨rfl, rfl⟩ | h
    · exact ⟨G, maps, dom, onto, rules⟩
    · obtain ⟨K, hK, -⟩ := Z2BM4.OrdinalChart.IsoGraph.restrict hM w.trans w'.trans
        ⟨maps, dom, onto, rules⟩ h
      exact ⟨K, hK⟩

end Piso

/-! ## Invariance of the stage formula -/

section Stage

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M
include hM

/-- The stage formula does not depend on the code of the tuple. -/
theorem stage_iso {H : Cls M} {X X' : Real M₂} {l a b a' b' : Num M₂} {f o f' o' : Real M₂}
    (ex : Enc X l ⟨f, o⟩ a b) (ex' : Enc X' l ⟨f', o'⟩ a' b')
    (w' : IsWellOrder (Code.mk f' o')) (fa' : member a' f') (fb' : member b' f')
    (ia : InitialIso ⟨f, o⟩ a ⟨f', o'⟩ a') (ib : InitialIso ⟨f, o⟩ b ⟨f', o'⟩ b') :
    StageTop H X → StageTop H X' := by
  have hM₂ := Reduct.reduct_models _ hM
  rintro ⟨f₀, o₀, l₀, a₀, b₀, e₀, w, ⟨fa, fb, hab⟩, hr⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ex e₀
  obtain ⟨P, hP, hPb, hPi⟩ := exists_piso hM₂ w w' fb fb' ib
  have hPa : column P a a' := by
    rcases hab with rfl | hlt
    · obtain rfl := Z2BM4.OrdinalChart.point_unique hM₂ w' fa' fb' ia ib
      exact hPb
    · obtain ⟨y, hy⟩ := hP.downL b b' a hPb hlt
      obtain rfl := Z2BM4.OrdinalChart.point_unique hM₂ w' (hP.dom a y hy).2 fa' (hPi a y hy) ia
      exact hy
  have hab' : a' = b' ∨ (Code.mk f' o').lt a' b' := by
    rcases hab with rfl | hlt
    · exact .inl ((hP.iso a a' a b' hPa hPb).1.mp rfl)
    · exact .inr ((hP.iso a a' b b' hPa hPb).2.mp hlt)
  obtain ⟨Q, hQ, hQi⟩ := Transport.exists_inv hM₂ hP
  refine ⟨f', o', l, a', b', ex', w', ⟨fa', fb', hab'⟩,
    fun size al cut nl F' hok hpar' hsk' U' hU' => ?_⟩
  -- pull the parameters back along `P`
  obtain ⟨F, hF⟩ := Transport.exists_comp hM₂ Q F' cut
  have hFf : Supply.Func F := by
    intro i v₁ v₂ h1 h2
    obtain ⟨-, w₁, hw₁, hq₁⟩ := (hF i v₁).mp h1
    obtain ⟨-, w₂, hw₂, hq₂⟩ := (hF i v₂).mp h2
    exact ((hQi.iso w₁ v₁ w₂ v₂ hq₁ hq₂).1).mp (hpar'.1 i w₁ w₂ hw₁ hw₂)
  have hF'F : ∀ i, below i cut → ∀ v', Val F' i v' → ∃ v, Val F i v ∧ column Q v' v := by
    intro i hi v' hv'
    obtain ⟨u, hu, hub⟩ := hpar'.2.1 i hi
    obtain rfl := hpar'.1 i v' u hv' hu
    obtain ⟨v, hv⟩ := hQi.downL b' b v' ((hQ b b').mpr hPb) hub
    exact ⟨v, (hF i v).mpr ⟨hi, v', hv', hv⟩, hv⟩
  have hFF' : ∀ i, below i cut → ∀ v, Val F i v → ∃ v', Val F' i v' ∧ column P v v' := by
    intro i hi v hv
    obtain ⟨-, v', hv', hq⟩ := (hF i v).mp hv
    exact ⟨v', hv', (hQ v v').mp hq⟩
  have hpar : Params ⟨f, o⟩ F a b cut l nl :=
    Transport.params_along hM₂ hQi ((hQ a a').mpr hPa) ((hQ b b').mpr hPb) hok hpar' hFf hF'F
  -- the class witness is unchanged
  have hsk : SatK H ⟨f, o⟩ F size al cut nl := by
    obtain ⟨f'', o'', G, w'', hG, hfield, hinc, hag, hat, hnd⟩ := hsk'
    refine ⟨f'', o'', G, w'', hG, hfield, hinc, fun i hi v u hv hu => ?_, hat, hnd⟩
    obtain ⟨-, v', hv', hq⟩ := (hF i v).mp hv
    exact (hPi v v' ((hQ v v').mp hq)).trans hM₂ (hag i hi v' u hv' hu)
  obtain ⟨U, hU⟩ := CodeForm.exists_fix hM₂ ⟨f, o⟩ w
  have hs := hr size al cut nl F hok hpar hsk U hU
  -- push the answer at `b` forward along `P`
  refine Transport.sat_along hM₂ hP hPb hok hpar hpar'.1 hFF'
    (fun l x y z x' y' z' _ _ _ hx hy hz h => ?_) (fun l x y x' y' _ _ _ _ hx hy h => ?_) hs
  · exact (Transport.transport hM₂ w hU hU' hP l x y z x' y' z' hx hy hz).mp h
  · exact (Transport.transport hM₂ w hU hU' hP l x y b x' y' b' hx hy hPb).mp h

variable {T : Cls M} {bd : Num (Reduct.reduct M)}
  (hT : ∀ X, inCls X T ↔ Above X bd ∨ StageTop T X)
include hT

/-- `Top` holds a tuple exactly when it holds every re-coding of it. -/
theorem mem_iso {X X' : Real M₂} {l a b a' b' : Num M₂} {f o f' o' : Real M₂}
    (ex : Enc X l ⟨f, o⟩ a b) (ex' : Enc X' l ⟨f', o'⟩ a' b')
    (w' : IsWellOrder (Code.mk f' o')) (fa' : member a' f') (fb' : member b' f')
    (ia : InitialIso ⟨f, o⟩ a ⟨f', o'⟩ a') (ib : InitialIso ⟨f, o⟩ b ⟨f', o'⟩ b')
    (h : inCls X T) : inCls X' T := by
  rcases (hT X).mp h with ⟨f₁, o₁, l₁, a₁, b₁, e₁, hl⟩ | hs
  · obtain ⟨rfl, -⟩ := enc_eq hM ex e₁
    exact (hT X').mpr (.inl ⟨f', o', l, a', b', ex', hl⟩)
  · exact (hT X').mpr (.inr (stage_iso hM ex ex' w' fa' fb' ia ib hs))

/-- Above `bd`, `Top` holds every tuple. -/
theorem topR_above {l : Num M₂} {V : Code M₂} {x y : Num M₂} (w : IsWellOrder V)
    (fx : member x V.field) (fy : member y V.field) (hl : below bd l) : TopR T l V x y := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨X, ex⟩ := exists_enc hM₂ l V x y
  exact ⟨X, V.field, V.order, x, y, ex, (hT X).mpr (.inl ⟨V.field, V.order, l, x, y, ex, hl⟩),
    w, fx, fy, InitialIso.refl hM₂ V x, InitialIso.refl hM₂ V y⟩

/-- A stage of `Top` read up to isomorphism is a stage of `Top`. -/
theorem mem_of_topR {X : Real M₂} {l x y : Num M₂} {f o : Real M₂}
    (ex : Enc X l ⟨f, o⟩ x y) (w : IsWellOrder (Code.mk f o)) (fx : member x f)
    (fy : member y f) (h : TopR T l ⟨f, o⟩ x y) : inCls X T := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨X'', f'', o'', x'', y'', e'', hX'', -, -, -, ix, iy⟩ := h
  exact mem_iso hM hT e'' ex w fx fy (ix.symm hM₂) (iy.symm hM₂) hX''

end Stage

end OneYBounds.TopIso
