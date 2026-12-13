import OneYBounds.ClassRec
import OneYBounds.CodeForm
import OneYBounds.Transport

/-!
# The top predicate

upper.md §5 item 3, in a model `M` of Π²₁-CA₀. A countable ordinal is the type
of a point in a well-order code of the reduct `M₂`. The class `Top` holds sets
`X` that encode `(l, V, a, b)` (`CodeForm.Enc`) with `Top_l(type a, type b)`:

```
Top_l(η, x) :⟺ η ≤ x ∧ ∀ Φ ∀ f (Sat_κ(Φ, f) ⇒ Sat_x(Φ, f))
```

for the queries `Φ` of layer `l` with parameters below `x` and layer-`l` roots
below `η`. `Sat_κ` (`SatK`) asks for a witness in any well-order code, with
values of the same types as the parameters below the cut, atoms in the fixed
point of the rule on its code, and needs read in `Top` up to isomorphism
(`TopR`). `Sat_x` is `Resemble.Sat` in the fixed point on `V`.

The stage of `X` is `(l, type a)`; `LtTop` is its lexicographic order. The stage
formula reads the class only at earlier stages (`stage_local`), the order is
transitive (`lt_trans`) and every nonempty class has a minimal member
(`lt_wf`). `ClassRec.exists_fix` then gives `Top` (`exists_top`).
-/

namespace OneYBounds.Top

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Arith3 (Fm3 inCls Cls)
open Form Check Supply SoundForm Keys Resemble CodeForm
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder IsoGraph InitialIso)


/-! ## Predicates -/

section Defs

variable {M : Structure.{0,0,0,0} sig₃}
local notation "M₂" => Reduct.reduct M

/-- `H` holds the stage `(l, type x, type y)`, read up to isomorphism. -/
def TopR (H : Cls M) (l : Num M₂) (V : Code M₂) (x y : Num M₂) : Prop :=
  ∃ (X f o : Real M₂) (x' y' : Num M₂), Enc X l ⟨f, o⟩ x' y' ∧ inCls X H ∧
    IsWellOrder (Code.mk f o) ∧ member x' f ∧ member y' f ∧
    InitialIso V x ⟨f, o⟩ x' ∧ InitialIso V y ⟨f, o⟩ y'

/-- The needs of `nl` hold for `G` in `H`. -/
def NeedsTop (H : Cls M) (V : Code M₂) (G : Real M₂) (nl : Num M₂) : Prop :=
  ∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p, d = pair l (pair r p) ∧
    ∃ x y, Val G r x ∧ Val G p y ∧ TopR H l V x y

/-- Below `cut`, the values of `G` in `V'` have the types of those of `F` in `V`. -/
def AgreeIso (V : Code M₂) (F : Real M₂) (V' : Code M₂) (G : Real M₂) (cut : Num M₂) : Prop :=
  ∀ i, below i cut → ∀ v w, Val F i v → Val G i w → InitialIso V v V' w

/-- The values of `G` below `size` lie in the field of `V`. -/
def InField (V : Code M₂) (G : Real M₂) (size : Num M₂) : Prop :=
  ∀ i, below i size → ∃ v, Val G i v ∧ member v V.field

/-- The query holds at the class top: `Sat_κ`. -/
def SatK (H : Cls M) (V : Code M₂) (F : Real M₂) (size al cut nl : Num M₂) : Prop :=
  ∃ f' o' G : Real M₂, IsWellOrder (Code.mk f' o') ∧ Supply.Func G ∧
    InField ⟨f', o'⟩ G size ∧ Inc ⟨f', o'⟩ G size ∧ AgreeIso V F ⟨f', o'⟩ G cut ∧
    (∀ U, FixOn ⟨f', o'⟩ U → Atoms U G al) ∧ NeedsTop H ⟨f', o'⟩ G nl

/-- The stage formula at `X`, read in `H`. -/
def StageTop (H : Cls M) (X : Real M₂) : Prop :=
  ∃ (f o : Real M₂) (l a b : Num M₂), Enc X l ⟨f, o⟩ a b ∧ IsWellOrder (Code.mk f o) ∧
    (member a f ∧ member b f ∧ (a = b ∨ (Code.mk f o).lt a b)) ∧
    ∀ size al cut nl, ∀ F, DiagOK size al cut l nl → Params ⟨f, o⟩ F a b cut l nl →
      SatK H ⟨f, o⟩ F size al cut nl → ∀ U, FixOn ⟨f, o⟩ U → Sat ⟨f, o⟩ U b size al cut nl F

/-- `X` encodes a tuple whose layer is above `bd`. -/
def Above (X : Real M₂) (bd : Num M₂) : Prop :=
  ∃ (f o : Real M₂) (l a b : Num M₂), Enc X l ⟨f, o⟩ a b ∧ below bd l

/-- The stage of `Y` is before that of `X`. -/
def LtTop (Y X : Real M₂) : Prop :=
  ∃ (f' o' : Real M₂) (l' a' b' : Num M₂), Enc Y l' ⟨f', o'⟩ a' b' ∧
    IsWellOrder (Code.mk f' o') ∧ member a' f' ∧
    ∃ (f o : Real M₂) (l a b : Num M₂), Enc X l ⟨f, o⟩ a b ∧ IsWellOrder (Code.mk f o) ∧
      member a f ∧ (below l' l ∨ (l' = l ∧ Z2BM4.OrdinalChart.Below ⟨f', o'⟩ a' ⟨f, o⟩ a))

/-- The layer of `Y` is below that of `X`: the part of `LtTop` that ignores the
ordinals. Its rank is `ω`. -/
def LtLayer (Y X : Real M₂) : Prop :=
  ∃ (f' o' : Real M₂) (l' a' b' : Num M₂), Enc Y l' ⟨f', o'⟩ a' b' ∧
    IsWellOrder (Code.mk f' o') ∧ member a' f' ∧
    ∃ (f o : Real M₂) (l a b : Num M₂), Enc X l ⟨f, o⟩ a b ∧ IsWellOrder (Code.mk f o) ∧
      member a f ∧ below l' l

end Defs

/-! ## Formulas -/

/-- `TopR` with the class `h` and the code `(Vf, Vo)`. -/
def topRF (h Vf Vo : Nat) (l x y : Tm) : Fm3 :=
  .exS (.exS (.exS (.ex (.ex (.and (.base (encF 2 1 0 (Tm.liftN 2 l) (.var 1) (.var 0)))
    (.and (.memC 2 h) (.base (.and (woF 1 0) (.and (.mem (.var 1) 1) (.and (.mem (.var 0) 1)
      (.and (initIsoF (Vf + 3) (Vo + 3) 1 0 (Tm.liftN 2 x) (.var 1))
        (initIsoF (Vf + 3) (Vo + 3) 1 0 (Tm.liftN 2 y) (.var 0)))))))))))))

/-- `NeedsTop`. -/
def needsTopF (h Vf Vo G : Nat) (nl : Tm) : Fm3 :=
  .ex (.and (.base (len (Tm.liftN 1 nl) (.var 0)))
    (.all (.imp (.base (.lt (.var 0) (.var 1)))
      (.ex (.and (.base (at_ (Tm.liftN 3 nl) (.var 1) (.var 0)))
        (.ex (.ex (.ex (.and (.base (.eq (.var 3) (pr (.var 2) (pr (.var 1) (.var 0)))))
          (.ex (.ex (.and (.base (.and (valF G (.var 3) (.var 1)) (valF G (.var 2) (.var 0))))
            (topRF h Vf Vo (.var 4) (.var 1) (.var 0))
          )))
        ))))
      ))
    ))
  )

/-- `AgreeIso`. -/
def agreeIsoF (Vf Vo F V'f V'o G : Nat) (cut : Tm) : Fm :=
  .ball cut (.all (.all (.imp (valF F (.var 2) (.var 1))
    (.imp (valF G (.var 2) (.var 0)) (initIsoF Vf Vo V'f V'o (.var 1) (.var 0))))))

/-- `InField`. -/
def inFieldF (Vf G : Nat) (size : Tm) : Fm :=
  .ball size (.ex (.and (valF G (.var 1) (.var 0)) (.mem (.var 0) Vf)))

/-- `SatK`. -/
def satKF (h Vf Vo F : Nat) (size al cut nl : Tm) : Fm3 :=
  .exS (.exS (.exS (
    .and (.base (woF 2 1)) (
    .and (.base (funcF 0)) (
    .and (.base (inFieldF 2 0 size)) (
    .and (.base (incF 0 2 1 size)) (
    .and (.base (agreeIsoF (Vf + 3) (Vo + 3) (F + 3) 2 1 0 cut)) (
    .and (.allS (.base (.imp (fixF 0 3 2) (atomsF 0 1 al)))) (needsTopF h 2 1 0 nl)
  ))))))))

/-- `StageTop` with `X` the set variable `0` and `H` the class variable `0`. -/
def stageF : Fm3 :=
  .exS (.exS (
   .ex (.ex (.ex (
    .and (.base (encF 2 1 0 (.var 2) (.var 1) (.var 0))) (
    .and (.base (woF 1 0)) (
    .and (.base (.and (.mem (.var 1) 1) (.and (.mem (.var 0) 1)
      (.or (.eq (.var 1) (.var 0)) (wltF 1 0 (.var 1) (.var 0)))))) (
     .all (.all (.all (.all (
      .allS (
       .imp (.base (diagOKF (.var 3) (.var 2) (.var 1) (.var 6) (.var 0))) (
       .imp (.base (paramsF 2 1 0 (.var 5) (.var 4) (.var 1) (.var 6) (.var 0))) (
       .imp (satKF 0 2 1 0 (.var 3) (.var 2) (.var 1) (.var 0)) (
        .allS (.base (.imp (fixF 0 3 2)
          (satF 0 3 2 1 (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))
       )))
      )
     ))))
    )))
   )))
  ))

/-- `Above` with `X` the set variable `0`. -/
def aboveF (bd : Tm) : Fm3 :=
  .exS (.exS (.ex (.ex (.ex (.base (.and (encF 2 1 0 (.var 2) (.var 1) (.var 0))
    (.lt (Tm.liftN 3 bd) (.var 2))))))))

/-- `Top` for the layers up to `bd`: the stage formula, and every tuple of a
layer above `bd`. -/
def stageBF (bd : Tm) : Fm3 := .or (aboveF bd) stageF

/-- `LtTop` with `Y`, `X` the set variables `0`, `1`. -/
def ltFm : Fm :=
  .exS (.exS (
   .ex (.ex (.ex (
    .and (encF 2 1 0 (.var 2) (.var 1) (.var 0)) (
    .and (woF 1 0) (
    .and (.mem (.var 1) 1) (
     .exS (.exS (
      .ex (.ex (.ex (
       .and (encF 5 1 0 (.var 2) (.var 1) (.var 0)) (
       .and (woF 1 0) (
       .and (.mem (.var 1) 1) (
        .or (.lt (.var 5) (.var 2)) (.and (.eq (.var 5) (.var 2)) (belowOF 3 2 1 0 (.var 4) (.var 1)))
       )))
      )))
     ))
    )))
   )))
  ))

/-- `LtLayer` with `Y`, `X` the set variables `0`, `1`. -/
def ltLayerFm : Fm :=
  .exS (.exS (
   .ex (.ex (.ex (
    .and (encF 2 1 0 (.var 2) (.var 1) (.var 0)) (
    .and (woF 1 0) (
    .and (.mem (.var 1) 1) (
     .exS (.exS (
      .ex (.ex (.ex (
       .and (encF 5 1 0 (.var 2) (.var 1) (.var 0)) (
       .and (woF 1 0) (
       .and (.mem (.var 1) 1) (.lt (.var 5) (.var 2))
       ))
      )))
     ))
    )))
   )))
  ))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M

variable {ν : Nat → Num (Reduct.reduct M)} {μ : Nat → Real (Reduct.reduct M)} {ρ : Nat → Cls M}

theorem holds_topRF (h Vf Vo : Nat) (l x y : Tm) :
    (topRF h Vf Vo l x y).holds ν μ ρ ↔
      TopR (ρ h) (l.val ν) ⟨μ Vf, μ Vo⟩ (x.val ν) (y.val ν) := by
  simp only [topRF, Fm3.holds, Fm.holds, holds_encF, holds_woF, holds_initIsoF, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.Tm.val, push_zero, push_succ]
  rfl

theorem holds_agreeIsoF (Vf Vo F V'f V'o G : Nat) (cut : Tm) :
    (agreeIsoF Vf Vo F V'f V'o G cut).holds ν μ ↔
      AgreeIso ⟨μ Vf, μ Vo⟩ (μ F) ⟨μ V'f, μ V'o⟩ (μ G) (cut.val ν) := by
  simp only [agreeIsoF, Fm.holds, holds_valF, holds_initIsoF, Arith.Tm.val, push_zero, push_succ]
  rfl

theorem holds_inFieldF (Vf G : Nat) (size : Tm) :
    (inFieldF Vf G size).holds ν μ ↔ ∀ i, below i (size.val ν) → ∃ v, Val (μ G) i v ∧ member v (μ Vf) := by
  simp only [inFieldF, Fm.holds, holds_valF, Arith.Tm.val, push_zero, push_succ]

include hM

theorem holds_needsTopF (h Vf Vo G : Nat) (nl : Tm) :
    (needsTopF h Vf Vo G nl).holds ν μ ρ ↔ NeedsTop (ρ h) ⟨μ Vf, μ Vo⟩ (μ G) (nl.val ν) := by
  have hM₂ := Reduct.reduct_models _ hM
  simp only [needsTopF, Fm3.holds, Fm.holds, holds_len hM₂, holds_at hM₂, holds_valF, holds_topRF,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, push_zero, push_succ, and_assoc]
  rfl

theorem holds_satKF (h Vf Vo F : Nat) (size al cut nl : Tm) :
    (satKF h Vf Vo F size al cut nl).holds ν μ ρ ↔
      SatK (ρ h) ⟨μ Vf, μ Vo⟩ (μ F) (size.val ν) (al.val ν) (cut.val ν) (nl.val ν) := by
  have hM₂ := Reduct.reduct_models _ hM
  simp only [satKF, Fm3.holds, Fm.holds, holds_woF, holds_funcF, holds_inFieldF, holds_incF,
    holds_agreeIsoF, holds_fixF hM₂, holds_atomsF hM₂, holds_needsTopF hM, push_zero, push_succ]
  rfl

theorem holds_stageF (X : Real M₂) (H : Cls M) :
    stageF.holds ν (push X μ) (push H ρ) ↔ StageTop H X := by
  have hM₂ := Reduct.reduct_models _ hM
  simp only [stageF, Fm3.holds, Fm.holds, holds_encF, holds_woF, holds_wltF, holds_diagOKF hM₂,
    holds_paramsF hM₂, holds_satKF hM, holds_fixF hM₂, holds_satF hM₂, Arith.Tm.val, push_zero,
    push_succ]
  rfl

omit hM in
theorem holds_aboveF (bd : Tm) (X : Real M₂) (ρ' : Nat → Cls M) :
    (aboveF bd).holds ν (push X μ) ρ' ↔ Above X (bd.val ν) := by
  simp only [aboveF, Fm3.holds, Fm.holds, holds_encF, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, push_zero, push_succ]
  rfl

theorem holds_stageBF (bd : Tm) (X : Real M₂) (H : Cls M) :
    (stageBF bd).holds ν (push X μ) (push H ρ) ↔ Above X (bd.val ν) ∨ StageTop H X := by
  simp only [stageBF, Fm3.holds, holds_aboveF, holds_stageF hM]

omit hM in
theorem holds_ltFm (Y X : Real M₂) :
    ltFm.holds (M := M₂) ν (push Y (push X μ)) ↔ LtTop Y X := by
  simp only [ltFm, Fm.holds, holds_encF, holds_woF, holds_belowOF, Arith.Tm.val, push_zero,
    push_succ]
  rfl

omit hM in
theorem holds_ltLayerFm (Y X : Real M₂) :
    ltLayerFm.holds (M := M₂) ν (push Y (push X μ)) ↔ LtLayer Y X := by
  simp only [ltLayerFm, Fm.holds, holds_encF, holds_woF, Arith.Tm.val, push_zero, push_succ]
  rfl

end Meaning

/-! ## The stage order and locality -/

section Order

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M
include hM

/-- Extensionality of sets. -/
theorem setExt {X Y : Real M₂} (h : ∀ n, member n X ↔ member n Y) : X = Y := by
  have ext : ∀ f g : Real M₂, (∀ x, member x f ↔ member x g) → f = g :=
    Reduct.reduct_models _ hM _ .extensionality
  exact ext X Y h

/-- An encoding determines its tuple. -/
theorem enc_eq {X : Real M₂} {l l' a a' b b' : Num M₂} {f o f' o' : Real M₂}
    (h : Enc X l ⟨f, o⟩ a b) (h' : Enc X l' ⟨f', o'⟩ a' b') :
    l = l' ∧ a = a' ∧ b = b' ∧ f = f' ∧ o = o' := by
  obtain ⟨rfl, rfl, rfl, hf, ho⟩ := enc_unique (Reduct.reduct_models _ hM) h h'
  exact ⟨rfl, rfl, rfl, setExt hM hf, setExt hM ho⟩

/-- `Below` is transitive. -/
theorem below_trans {A B C : Code M₂} {a b c : Num M₂} (wb : IsWellOrder B) (wc : IsWellOrder C)
    (h1 : Z2BM4.OrdinalChart.Below A a B b) (h2 : Z2BM4.OrdinalChart.Below B b C c) :
    Z2BM4.OrdinalChart.Below A a C c := by
  obtain ⟨r, rc, br⟩ := h2
  obtain ⟨s, sr, as⟩ := Z2BM4.OrdinalChart.pullBelow (Reduct.reduct_models _ hM) wb.trans wc.trans h1 br
  exact ⟨s, wc.trans sr rc, as⟩

/-- The stage order is transitive. -/
theorem lt_trans {X Y Z : Real M₂} (h1 : LtTop Z Y) (h2 : LtTop Y X) : LtTop Z X := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f'', o'', l'', a'', b'', ez, wz, az, f', o', l', a', b', ey, wy, ay, hzy⟩ := h1
  obtain ⟨f₁, o₁, l₁, a₁, b₁, ey₁, -, -, f, o, l, a, b, ex, wx, ax, hyx⟩ := h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ey₁ ey
  refine ⟨f'', o'', l'', a'', b'', ez, wz, az, f, o, l, a, b, ex, wx, ax, ?_⟩
  rcases hzy with h | ⟨rfl, hb⟩ <;> rcases hyx with h' | ⟨rfl, hb'⟩
  · exact .inl (Z2BM4.DiagramPairing.below_trans hM₂ h h')
  · exact .inl h
  · exact .inl h'
  · exact .inr ⟨rfl, below_trans hM wy wx hb hb'⟩

/-- Every nonempty class has a minimal member for the stage order. -/
theorem lt_wf (D : Cls M) (hD : ∃ Y, inCls Y D) :
    ∃ Y, inCls Y D ∧ ∀ Z, LtTop Z Y → ¬ inCls Z D := by
  have hM₂ := Reduct.reduct_models _ hM
  -- the layers of the valid members
  let layerF : Fm3 := .exS (.and (.memC 0 0) (.base (.exS (.exS (.ex (.ex
    (.and (encF 2 1 0 (.var 2) (.var 1) (.var 0)) (.and (woF 1 0) (.mem (.var 1) 1)))))))))
  obtain ⟨L, hL⟩ := Arith3.setOfCF hM layerF (⟨trivial, trivial⟩)
    (fun _ => Z2BM4.DiagramColumns.zero M₂) (fun _ => Classical.choice (M.nonempty _))
    (push D (fun _ => D))
    (fun l => ∃ Y, inCls Y D ∧ ∃ (f o : Real M₂) (a b : Num M₂), Enc Y l ⟨f, o⟩ a b ∧
      IsWellOrder (Code.mk f o) ∧ member a f)
    (fun l => by
      simp only [layerF, Fm3.holds, Fm.holds, holds_encF, holds_woF, Arith.Tm.val, push_zero,
        push_succ])
  by_cases hval : ∃ l, member (M := M₂) l L
  · obtain ⟨l₀, hl₀, hleast⟩ := Z2BM4.FirstGap.leastNumber hM₂ L hval
    obtain ⟨Y₀, hY₀, f₀, o₀, a₀, b₀, e₀, w₀, fa₀⟩ := (hL l₀).mp hl₀
    -- the points of `(f₀, o₀)` up to `a₀` whose type is that of a member of layer `l₀`
    let qF : Fm3 := .and (.base (.or (.eq (.var 0) (.var 2)) (wltF 0 1 (.var 0) (.var 2))))
      (.exS (.and (.memC 0 0) (.base (.exS (.exS (.ex (.ex (.and (encF 2 1 0 (.var 3) (.var 1) (.var 0))
        (.and (woF 1 0) (.and (.mem (.var 1) 1) (initIsoF 1 0 3 4 (.var 1) (.var 2))))))))))))
    obtain ⟨Q, hQ⟩ := Arith3.setOfCF hM qF (⟨trivial, trivial, trivial⟩)
      (push l₀ (push a₀ (fun _ => a₀))) (push f₀ (push o₀ (fun _ => o₀))) (push D (fun _ => D))
      (fun d => (d = a₀ ∨ (Code.mk f₀ o₀).lt d a₀) ∧ ∃ Y, inCls Y D ∧
        ∃ (f o : Real M₂) (a b : Num M₂), Enc Y l₀ ⟨f, o⟩ a b ∧ IsWellOrder (Code.mk f o) ∧
          member a f ∧ InitialIso ⟨f, o⟩ a ⟨f₀, o₀⟩ d)
      (fun d => by
        simp only [qF, Fm3.holds, Fm.holds, holds_encF, holds_woF, holds_wltF, holds_initIsoF,
          Arith.Tm.val, push_zero, push_succ])
    obtain ⟨d₀, fd₀, qd₀, dmin⟩ := w₀.minimum Q ⟨a₀, fa₀, (hQ a₀).mpr ⟨.inl rfl, Y₀, hY₀, f₀, o₀,
      a₀, b₀, e₀, w₀, fa₀, Z2BM4.OrdinalChart.InitialIso.refl hM₂ _ _⟩⟩
    obtain ⟨hd₀, Y₁, hY₁, f₁, o₁, a₁, b₁, e₁, w₁, fa₁, iso₁⟩ := (hQ d₀).mp qd₀
    refine ⟨Y₁, hY₁, fun Z hZ hZD => ?_⟩
    obtain ⟨f', o', l', a', b', ez, wz, az, f, o, l, a, b, ey, -, -, hzy⟩ := hZ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ey e₁
    rcases hzy with hlt | ⟨rfl, hb⟩
    · exact hleast l' hlt ((hL l').mpr ⟨Z, hZD, f', o', a', b', ez, wz, az⟩)
    · obtain ⟨r, rd, iso⟩ := Z2BM4.OrdinalChart.pullBelow hM₂ w₁.trans w₀.trans hb iso₁
      refine dmin r rd ((hQ r).mpr ⟨.inr ?_, Z, hZD, f', o', a', b', ez, wz, az, iso⟩)
      rcases hd₀ with rfl | h
      · exact rd
      · exact w₀.trans rd h
  · obtain ⟨Y, hY⟩ := hD
    refine ⟨Y, hY, fun Z hZ _ => hval ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, f, o, l, a, b, ey, wy, ay, -⟩ := hZ
    exact ⟨l, (hL l).mpr ⟨Y, hY, f, o, a, b, ey, wy, ay⟩⟩

omit hM in
/-- A layer below is a stage before. -/
theorem ltTop_of_ltLayer {Y X : Real M₂} (h : LtLayer Y X) : LtTop Y X := by
  obtain ⟨f', o', l', a', b', ey, wy, ay, f, o, l, a, b, ex, wx, ax, hl⟩ := h
  exact ⟨f', o', l', a', b', ey, wy, ay, f, o, l, a, b, ex, wx, ax, .inl hl⟩

/-- The layer order is transitive. -/
theorem layer_trans {X Y Z : Real M₂} (h1 : LtLayer Z Y) (h2 : LtLayer Y X) : LtLayer Z X := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f'', o'', l'', a'', b'', ez, wz, az, f', o', l', a', b', ey, wy, ay, hzy⟩ := h1
  obtain ⟨f₁, o₁, l₁, a₁, b₁, ey₁, -, -, f, o, l, a, b, ex, wx, ax, hyx⟩ := h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ey₁ ey
  exact ⟨f'', o'', l'', a'', b'', ez, wz, az, f, o, l, a, b, ex, wx, ax,
    Z2BM4.DiagramPairing.below_trans hM₂ hzy hyx⟩

/-- Every nonempty class has a minimal member for the layer order. -/
theorem layer_wf (D : Cls M) (hD : ∃ Y, inCls Y D) :
    ∃ Y, inCls Y D ∧ ∀ Z, LtLayer Z Y → ¬ inCls Z D := by
  have hM₂ := Reduct.reduct_models _ hM
  -- the layers of the valid members
  let layerF : Fm3 := .exS (.and (.memC 0 0) (.base (.exS (.exS (.ex (.ex
    (.and (encF 2 1 0 (.var 2) (.var 1) (.var 0)) (.and (woF 1 0) (.mem (.var 1) 1)))))))))
  obtain ⟨L, hL⟩ := Arith3.setOfCF hM layerF (⟨trivial, trivial⟩)
    (fun _ => Z2BM4.DiagramColumns.zero M₂) (fun _ => Classical.choice (M.nonempty _))
    (push D (fun _ => D))
    (fun l => ∃ Y, inCls Y D ∧ ∃ (f o : Real M₂) (a b : Num M₂), Enc Y l ⟨f, o⟩ a b ∧
      IsWellOrder (Code.mk f o) ∧ member a f)
    (fun l => by
      simp only [layerF, Fm3.holds, Fm.holds, holds_encF, holds_woF, Arith.Tm.val, push_zero,
        push_succ])
  by_cases hval : ∃ l, member (M := M₂) l L
  · obtain ⟨l₀, hl₀, hleast⟩ := Z2BM4.FirstGap.leastNumber hM₂ L hval
    obtain ⟨Y₀, hY₀, f₀, o₀, a₀, b₀, e₀, -, -⟩ := (hL l₀).mp hl₀
    refine ⟨Y₀, hY₀, fun Z hZ hZD => ?_⟩
    obtain ⟨f', o', l', a', b', ez, wz, az, f, o, l, a, b, ey, -, -, hl⟩ := hZ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ey e₀
    exact hleast l' hl ((hL l').mpr ⟨Z, hZD, f', o', a', b', ez, wz, az⟩)
  · obtain ⟨Y, hY⟩ := hD
    refine ⟨Y, hY, fun Z hZ _ => hval ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, f, o, l, a, b, ey, wy, ay, -⟩ := hZ
    exact ⟨l, (hL l).mpr ⟨Y, hY, f, o, a, b, ey, wy, ay⟩⟩

/-- A need of a valid query is read at an earlier stage. -/
theorem need_before {X : Real M₂} {l a b size al cut nl : Num M₂} {f o : Real M₂}
    {F f' o' G : Real M₂} (ex : Enc X l ⟨f, o⟩ a b) (wx : IsWellOrder (Code.mk f o))
    (ax : member a f) (hok : DiagOK size al cut l nl) (hpar : Params ⟨f, o⟩ F a b cut l nl)
    (hag : AgreeIso ⟨f, o⟩ F ⟨f', o'⟩ G cut) {n idx d l' r p x : Num M₂} (hn : Len nl n)
    (hidx : below idx n) (hd : At nl idx d) (hdl : d = pair l' (pair r p)) (hx : Val G r x)
    {X'' f'' o'' : Real M₂} {x'' y'' : Num M₂} (e'' : Enc X'' l' ⟨f'', o''⟩ x'' y'')
    (w'' : IsWellOrder (Code.mk f'' o'')) (fx'' : member x'' f'')
    (iso : InitialIso ⟨f', o'⟩ x ⟨f'', o''⟩ x'') : LtTop X'' X := by
  have hM₂ := Reduct.reduct_models _ hM
  refine ⟨f'', o'', l', x'', y'', e'', w'', fx'', f, o, l, a, b, ex, wx, ax, ?_⟩
  obtain ⟨-, -, ⟨m0, hm0, hnv⟩⟩ := hok
  obtain rfl := len_unique hM₂ hn hm0
  obtain ⟨d', hd', l₂, r₂, p₂, h1, -, -, hlK, hcutr⟩ := hnv idx hidx
  obtain rfl := at_unique hM₂ hd hd'
  rw [hdl] at h1
  obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM₂ h1
  obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM₂ h2
  rcases (Z2BM4.DiagramColumns.below_succ hM₂ l' l).mp hlK with h | rfl
  · exact .inl h
  · refine .inr ⟨rfl, ?_⟩
    obtain ⟨-, -, ⟨k0, hk0, hnm⟩⟩ := hpar
    obtain rfl := len_unique hM₂ hk0 hn
    obtain ⟨d2, hd2, l3, r3, p3, h4, hv⟩ := hnm idx hidx
    obtain rfl := at_unique hM₂ hd hd2
    rw [hdl] at h4
    obtain ⟨rfl, h5⟩ := Z2BM4.DiagramPairing.injective hM₂ h4
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM₂ h5
    obtain ⟨v, hv, hva⟩ := hv rfl
    have i1 := hag r (hcutr rfl) v x hv hx
    exact ⟨v, hva, (i1.trans hM₂ iso).symm hM₂⟩

/-- The needs read `H` only at earlier stages. -/
theorem needs_local {H H' : Cls M} {X : Real M₂} (hHH : ∀ Y, LtTop Y X → (inCls Y H ↔ inCls Y H'))
    {l a b size al cut nl : Num M₂} {f o : Real M₂} {F f' o' G : Real M₂}
    (ex : Enc X l ⟨f, o⟩ a b) (wx : IsWellOrder (Code.mk f o)) (ax : member a f)
    (hok : DiagOK size al cut l nl) (hpar : Params ⟨f, o⟩ F a b cut l nl)
    (hag : AgreeIso ⟨f, o⟩ F ⟨f', o'⟩ G cut) :
    NeedsTop H ⟨f', o'⟩ G nl → NeedsTop H' ⟨f', o'⟩ G nl := by
  rintro ⟨n, hn, hnd⟩
  refine ⟨n, hn, fun idx hidx => ?_⟩
  obtain ⟨d, hd, l', r, p, hdl, x, y, hx, hy, X'', f'', o'', x'', y'', e'', hX'', w'', fx'', fy'',
    i1, i2⟩ := hnd idx hidx
  refine ⟨d, hd, l', r, p, hdl, x, y, hx, hy, X'', f'', o'', x'', y'', e'', ?_, w'', fx'', fy'', i1, i2⟩
  exact (hHH X'' (need_before hM ex wx ax hok hpar hag hn hidx hd hdl hx e'' w'' fx'' i1)).mp hX''

/-- The stage formula reads the class only at earlier stages. -/
theorem stage_local (H H' : Cls M) (X : Real M₂)
    (hHH : ∀ Y, LtTop Y X → (inCls Y H ↔ inCls Y H')) : StageTop H X ↔ StageTop H' X := by
  have sat : ∀ {H H' : Cls M}, (∀ Y, LtTop Y X → (inCls Y H ↔ inCls Y H')) →
      ∀ {l a b size al cut nl : Num M₂} {f o F : Real M₂}, Enc X l ⟨f, o⟩ a b →
      IsWellOrder (Code.mk f o) → member a f → DiagOK size al cut l nl →
      Params ⟨f, o⟩ F a b cut l nl → SatK H ⟨f, o⟩ F size al cut nl →
      SatK H' ⟨f, o⟩ F size al cut nl := by
    intro H H' hHH l a b size al cut nl f o F ex wx ax hok hpar
    rintro ⟨f', o', G, w', hG, hfield, hinc, hag, hat, hnd⟩
    exact ⟨f', o', G, w', hG, hfield, hinc, hag, hat, needs_local hM hHH ex wx ax hok hpar hag hnd⟩
  have hHH' : ∀ Y, LtTop Y X → (inCls Y H' ↔ inCls Y H) := fun Y hY => (hHH Y hY).symm
  constructor
  · rintro ⟨f, o, l, a, b, ex, wx, hab, hr⟩
    exact ⟨f, o, l, a, b, ex, wx, hab, fun size al cut nl F hok hpar hs =>
      hr size al cut nl F hok hpar (sat hHH' ex wx hab.1 hok hpar hs)⟩
  · rintro ⟨f, o, l, a, b, ex, wx, hab, hr⟩
    exact ⟨f, o, l, a, b, ex, wx, hab, fun size al cut nl F hok hpar hs =>
      hr size al cut nl F hok hpar (sat hHH ex wx hab.1 hok hpar hs)⟩

omit hM in
theorem stageF_CF : stageF.CF := by
  simp only [stageF, satKF, needsTopF, topRF, Fm3.CF, and_self]

omit hM in
theorem stageBF_CF (bd : Tm) : (stageBF bd).CF := by
  simp only [stageBF, aboveF, stageF, satKF, needsTopF, topRF, Fm3.CF, and_self]

/-- The class `Top` for the layers up to `bd` exists. -/
theorem exists_top (bd : Tm) (fix : ClassRec.RecFix M (.base ltFm) (stageBF bd))
    (ν : Nat → Num M₂) : ∃ T : Cls M, ∀ X, inCls X T ↔ Above X (bd.val ν) ∨ StageTop T X := by
  let μ : Nat → Real M₂ := fun _ => Classical.choice (M.nonempty _)
  let ρ : Nat → Cls M := fun _ => Classical.choice (M.nonempty _)
  have hlt : ∀ Y X, ClassRec.Lt (.base ltFm) ν μ ρ Y X ↔ LtTop Y X := by
    intro Y X
    unfold ClassRec.Lt
    exact holds_ltFm Y X
  have hst : ∀ H Y, ClassRec.Stage (stageBF bd) ν μ ρ H Y ↔ Above Y (bd.val ν) ∨ StageTop H Y := by
    intro H Y
    unfold ClassRec.Stage
    exact holds_stageBF hM bd Y H
  have trans : ∀ X Y Z, ClassRec.Lt (.base ltFm) ν μ ρ Z Y → ClassRec.Lt (.base ltFm) ν μ ρ Y X →
      ClassRec.Lt (.base ltFm) ν μ ρ Z X := fun X Y Z h1 h2 =>
    (hlt Z X).mpr (lt_trans hM ((hlt Z Y).mp h1) ((hlt Y X).mp h2))
  have wf : ∀ D : Cls M, (∃ Y, inCls Y D) →
      ∃ Y, inCls Y D ∧ ∀ Z, ClassRec.Lt (.base ltFm) ν μ ρ Z Y → ¬ inCls Z D := by
    intro D hD
    obtain ⟨Y, hY, hmin⟩ := lt_wf hM D hD
    exact ⟨Y, hY, fun Z hZ => hmin Z ((hlt Z Y).mp hZ)⟩
  have loc : ∀ H H' X, (∀ Y, ClassRec.Lt (.base ltFm) ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
      (ClassRec.Stage (stageBF bd) ν μ ρ H X ↔ ClassRec.Stage (stageBF bd) ν μ ρ H' X) := by
    intro H H' X hHH
    rw [hst, hst, stage_local hM H H' X fun Y hY => hHH Y ((hlt Y X).mpr hY)]
  obtain ⟨T, hT⟩ := fix trans wf loc
  exact ⟨T, fun X => (hT X).trans (hst T X)⟩

end Order

end OneYBounds.Top
