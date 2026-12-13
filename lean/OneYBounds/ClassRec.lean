import OneYBounds.Arith3

/-!
# Recursion along a well-founded relation on sets, in models of Π²₁-CA₀

Lemma B of upper.md §4 in the form used in §5, where each stage is given by a
formula without class quantifiers. Let `Lt Y X` be a transitive relation on
sets, defined by a class-free formula `lt`, such that every nonempty class has
an `Lt`-minimal member. Let `Stage H X` be defined by a class-free formula `st`
with a class parameter `H`, and depend only on the members of `H` below `X`.
Then there is a class `T` with `X ∈ T ↔ Stage T X` for every set `X`
(`exists_fix`).

The proof is that of `Π¹₁-CA₀ ⊢ ATR₀`, one type higher. A hierarchy below `X` is
a class satisfying the recursion at the sets below `X` (`Hier`). Two
hierarchies agree where both are defined (`agree`), by an `Lt`-minimal
disagreement. The sets without a hierarchy form a class by Π²₁ comprehension;
an `Lt`-minimal one would get a hierarchy by gluing the hierarchies below it
with a Π²₁ formula, so there is none. The same gluing gives `T`.
-/

namespace OneYBounds.ClassRec

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Arith (push push_zero push_succ)
open Arith3

variable {M : Structure.{0,0,0,0} sig₃}

section Defs

variable (lt st : Fm3) (ν : Nat → Num M) (μ : Nat → Real M) (ρ : Nat → Cls M)

/-- `Y` is below `X`: set variables `0`, `1` of `lt` are `Y`, `X`. -/
def Lt (Y X : Real M) : Prop := lt.holds ν (push Y (push X μ)) ρ

/-- The stage at `Y` read in `H`: set variable `0` of `st` is `Y`, class
variable `0` is `H`. -/
def Stage (H : Cls M) (Y : Real M) : Prop := st.holds ν (push Y μ) (push H ρ)

/-- `H` satisfies the recursion below `X`. -/
def Hier (H : Cls M) (X : Real M) : Prop :=
  ∀ Y, Lt lt ν μ ρ Y X → (inCls Y H ↔ Stage st ν μ ρ H Y)

end Defs

/-! ## Formulas -/

/-- `Hier H X` with `X` set variable `0` and `H` class variable `0`. -/
def hierF (lt st : Fm3) : Fm3 :=
  .allS (.imp (lt.rn id id (· + 1)) (.iff (.memC 0 0) (st.rn id (up (· + 1)) id)))

/-- No hierarchy below `X`. -/
def emptyF (lt st : Fm3) : Fm3 := .allC (.not (hierF lt st))

/-- Every hierarchy below `Y` puts `Y` in. -/
def topF (lt st : Fm3) : Fm3 := .allC (.imp (hierF lt st) st)

/-- `Y` is below `X` (set variable `1`) and every hierarchy below `Y` puts `Y` in. -/
def glueF (lt st : Fm3) : Fm3 :=
  .allC (.and (lt.rn id id (· + 1))
    (.imp ((hierF lt st).rn id (up (· + 1)) id) (st.rn id (up (· + 1)) id)))

/-- Set renaming for `Lt Y X` with `Y`, `X`, `X'` the set variables `0`, `1`, `2`. -/
def s1 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | j + 2 => j + 3

/-- Set renaming for `Lt Y X'` with `Y`, `X`, `X'` the set variables `0`, `1`, `2`. -/
def s2 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | j + 2 => j + 3

/-- `Y` is below `X` and `X'`, and the classes `H`, `H'` differ at `Y`. -/
def diffF (lt : Fm3) : Fm3 :=
  .and (lt.rn id s1 (· + 2)) (.and (lt.rn id s2 (· + 2)) (.not (.iff (.memC 0 0) (.memC 0 1))))

section Holds

variable (lt st : Fm3) (ν : Nat → Num M) (μ : Nat → Real M) (ρ : Nat → Cls M)

theorem holds_hierF (X : Real M) (H : Cls M) :
    (hierF lt st).holds ν (push X μ) (push H ρ) ↔ Hier lt st ν μ ρ H X := by
  simp only [hierF, Fm3.holds, Fm3.holds_rn, push_up]
  exact Iff.rfl

theorem holds_emptyF (X : Real M) :
    (emptyF lt st).holds ν (push X μ) ρ ↔ ∀ H, ¬ Hier lt st ν μ ρ H X := by
  simp only [emptyF, Fm3.holds, holds_hierF]

theorem holds_topF (Y : Real M) :
    (topF lt st).holds ν (push Y μ) ρ ↔ ∀ H, Hier lt st ν μ ρ H Y → Stage st ν μ ρ H Y := by
  simp only [topF, Fm3.holds, holds_hierF]
  exact Iff.rfl

theorem holds_glueF (X Y : Real M) :
    (glueF lt st).holds ν (push Y (push X μ)) ρ ↔
      ∀ H, Lt lt ν μ ρ Y X ∧ (Hier lt st ν μ ρ H Y → Stage st ν μ ρ H Y) := by
  simp only [glueF, Fm3.holds, Fm3.holds_rn, push_up]
  refine forall_congr' fun H => and_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  exact holds_hierF lt st ν μ ρ Y H

theorem holds_diffF (X X' Y : Real M) (H H' : Cls M) :
    (diffF lt).holds ν (push Y (push X (push X' μ))) (push H (push H' ρ)) ↔
      Lt lt ν μ ρ Y X ∧ Lt lt ν μ ρ Y X' ∧ ¬ (inCls Y H ↔ inCls Y H') := by
  have e1 : (fun j => push Y (push X (push X' μ)) (s1 j)) = push Y (push X μ) := by
    funext j; rcases j with _ | _ | j <;> rfl
  have e2 : (fun j => push Y (push X (push X' μ)) (s2 j)) = push Y (push X' μ) := by
    funext j; rcases j with _ | _ | j <;> rfl
  simp only [diffF, Fm3.holds, Fm3.holds_rn, e1, e2]
  exact Iff.rfl

end Holds

theorem hierF_CF {lt st : Fm3} (hlt : lt.CF) (hst : st.CF) : (hierF lt st).CF :=
  ⟨Fm3.rn_CF _ _ _ lt hlt, trivial, Fm3.rn_CF _ _ _ st hst⟩

/-! ## The recursion -/

section Recursion

variable (hM : Theory.Models M (theory₃ 1)) {lt st : Fm3} (hlt : lt.CF) (hst : st.CF)
  {ν : Nat → Num M} {μ : Nat → Real M} {ρ : Nat → Cls M}
  (trans : ∀ X Y Z, Lt lt ν μ ρ Z Y → Lt lt ν μ ρ Y X → Lt lt ν μ ρ Z X)
  (wf : ∀ D : Cls M, (∃ Y, inCls Y D) →
    ∃ Y, inCls Y D ∧ ∀ Z, Lt lt ν μ ρ Z Y → ¬ inCls Z D)
  (loc : ∀ H H' X, (∀ Y, Lt lt ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
    (Stage st ν μ ρ H X ↔ Stage st ν μ ρ H' X))

include hM hlt trans wf in
/-- Two hierarchies agree below both of their ends. -/
theorem agree {H H' : Cls M} {X X' : Real M} (hH : Hier lt st ν μ ρ H X)
    (hH' : Hier lt st ν μ ρ H' X')
    (loc : ∀ H H' X, (∀ Y, Lt lt ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
      (Stage st ν μ ρ H X ↔ Stage st ν μ ρ H' X)) :
    ∀ Y, Lt lt ν μ ρ Y X → Lt lt ν μ ρ Y X' → (inCls Y H ↔ inCls Y H') := by
  obtain ⟨D, hD⟩ := classOf hM (diffF lt) (.matrix ⟨Fm3.rn_CF _ _ _ lt hlt,
      Fm3.rn_CF _ _ _ lt hlt, ⟨trivial, trivial⟩⟩) ν (push X (push X' μ)) (push H (push H' ρ))
    (fun Y => Lt lt ν μ ρ Y X ∧ Lt lt ν μ ρ Y X' ∧ ¬ (inCls Y H ↔ inCls Y H'))
    (fun Y => holds_diffF lt ν μ ρ X X' Y H H')
  intro Y hY hY'
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨Y₀, hY₀, hmin⟩ := wf D ⟨Y, (hD Y).mpr ⟨hY, hY', hne⟩⟩
  obtain ⟨h1, h2, h3⟩ := (hD Y₀).mp hY₀
  apply h3
  rw [hH Y₀ h1, hH' Y₀ h2]
  refine loc H H' Y₀ fun Z hZ => Classical.byContradiction fun hz => hmin Z hZ ?_
  exact (hD Z).mpr ⟨trans _ _ _ hZ h1, trans _ _ _ hZ h2, hz⟩

include hM hlt trans wf loc

/-- Two hierarchies below `X` give the same stage at `X`. -/
theorem value {H H' : Cls M} {X : Real M} (hH : Hier lt st ν μ ρ H X)
    (hH' : Hier lt st ν μ ρ H' X) : Stage st ν μ ρ H X ↔ Stage st ν μ ρ H' X :=
  loc H H' X fun Y hY => agree hM hlt trans wf hH hH' loc Y hY hY

/-- A hierarchy below `Y` reads the value of the stage at each `Z` below `Y`. -/
theorem below_eq {H H' : Cls M} {Y Z : Real M} (hH : Hier lt st ν μ ρ H Y)
    (hZ : Lt lt ν μ ρ Z Y) (hH' : Hier lt st ν μ ρ H' Z) :
    inCls Z H ↔ Stage st ν μ ρ H' Z :=
  (hH Z hZ).trans (loc H H' Z fun W hW =>
    agree hM hlt trans wf hH hH' loc W (trans _ _ _ hW hZ) hW)

/-- A class that collects the values of the hierarchies satisfies the recursion. -/
theorem fix_on (K : Cls M) (P : Real M → Prop) (down : ∀ Y Z, P Y → Lt lt ν μ ρ Z Y → P Z)
    (ex : ∀ Y, P Y → ∃ H, Hier lt st ν μ ρ H Y)
    (hK : ∀ Y, P Y → (inCls Y K ↔ ∀ H, Hier lt st ν μ ρ H Y → Stage st ν μ ρ H Y)) :
    ∀ Y, P Y → (inCls Y K ↔ Stage st ν μ ρ K Y) := by
  have read : ∀ Y, P Y → ∀ H, Hier lt st ν μ ρ H Y → (inCls Y K ↔ Stage st ν μ ρ H Y) := by
    intro Y hY H hH
    rw [hK Y hY]
    exact ⟨fun h => h H hH, fun h H' hH' => (value hM hlt trans wf loc hH hH').mp h⟩
  intro Y hY
  obtain ⟨H, hH⟩ := ex Y hY
  rw [read Y hY H hH]
  refine loc H K Y fun Z hZ => ?_
  have hPZ := down Y Z hY hZ
  obtain ⟨H', hH'⟩ := ex Z hPZ
  rw [below_eq hM hlt trans wf loc hH hZ hH', read Z hPZ H' hH']

include hst in
/-- The recursion has a solution. -/
theorem exists_fix : ∃ T : Cls M, ∀ X, inCls X T ↔ Stage st ν μ ρ T X := by
  have all_hier : ∀ X, ∃ H, Hier lt st ν μ ρ H X := by
    refine Classical.byContradiction fun hne => ?_
    have hne' : ∃ X, ∀ H, ¬ Hier lt st ν μ ρ H X := by
      refine Classical.byContradiction fun h => hne fun X => ?_
      exact Classical.byContradiction fun hX => h ⟨X, fun H hH => hX ⟨H, hH⟩⟩
    obtain ⟨E, hE⟩ := classOf hM (emptyF lt st) (.allC (.matrix (hierF_CF hlt hst))) ν μ ρ
      (fun X => ∀ H, ¬ Hier lt st ν μ ρ H X) (fun X => holds_emptyF lt st ν μ ρ X)
    obtain ⟨X, hX⟩ := hne'
    obtain ⟨X₀, hX₀, hmin⟩ := wf E ⟨X, (hE X).mpr hX⟩
    obtain ⟨G, hG⟩ := classOf hM (glueF lt st)
      (.allC (.matrix ⟨Fm3.rn_CF _ _ _ lt hlt, Fm3.rn_CF _ _ _ _ (hierF_CF hlt hst),
        Fm3.rn_CF _ _ _ st hst⟩)) ν (push X₀ μ) ρ
      (fun Y => ∀ H, Lt lt ν μ ρ Y X₀ ∧ (Hier lt st ν μ ρ H Y → Stage st ν μ ρ H Y))
      (fun Y => holds_glueF lt st ν μ ρ X₀ Y)
    have ex : ∀ Y, Lt lt ν μ ρ Y X₀ → ∃ H, Hier lt st ν μ ρ H Y := by
      intro Y hY
      refine Classical.byContradiction fun h => hmin Y hY ((hE Y).mpr fun H hH => h ⟨H, hH⟩)
    have hier : Hier lt st ν μ ρ G X₀ :=
      fix_on hM hlt trans wf loc G (fun Y => Lt lt ν μ ρ Y X₀)
        (fun Y Z hY hZ => trans _ _ _ hZ hY) ex
        (fun Y hY => (hG Y).trans ⟨fun h H => (h H).2, fun h H => ⟨hY, h H⟩⟩)
    exact (hE X₀).mp hX₀ G hier
  obtain ⟨T, hT⟩ := classOf hM (topF lt st) (.allC (.matrix ⟨hierF_CF hlt hst, hst⟩)) ν μ ρ
    (fun Y => ∀ H, Hier lt st ν μ ρ H Y → Stage st ν μ ρ H Y)
    (fun Y => holds_topF lt st ν μ ρ Y)
  exact ⟨T, fun X => fix_on hM hlt trans wf loc T (fun _ => True) (fun _ _ _ _ => trivial)
    (fun Y _ => all_hier Y) (fun Y _ => hT Y) X trivial⟩

end Recursion

/-! ## The recursion of one pair of formulas as a hypothesis

`RecFix M lt st` says that in `M` the recursion of `st` along `lt` has a
solution for all parameters for which `lt` is transitive and well-founded on
classes and `st` is local. Lemma C' uses it for two pairs only (`Top`, `Val`).
In a model of Π²₁-CA₀ it holds for every class-free pair (`recFix_of_one`);
the theories of `Weak` assume it as an axiom schema. -/

/-- The recursion of `st` along `lt` has a solution in `M`. -/
def RecFix (M : Structure.{0,0,0,0} sig₃) (lt st : Fm3) : Prop :=
  ∀ {ν : Nat → Num M} {μ : Nat → Real M} {ρ : Nat → Cls M},
    (∀ X Y Z, Lt lt ν μ ρ Z Y → Lt lt ν μ ρ Y X → Lt lt ν μ ρ Z X) →
    (∀ D : Cls M, (∃ Y, inCls Y D) → ∃ Y, inCls Y D ∧ ∀ Z, Lt lt ν μ ρ Z Y → ¬ inCls Z D) →
    (∀ H H' X, (∀ Y, Lt lt ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
      (Stage st ν μ ρ H X ↔ Stage st ν μ ρ H' X)) →
    ∃ T : Cls M, ∀ X, inCls X T ↔ Stage st ν μ ρ T X

/-- In a model of Π²₁-CA₀ every class-free recursion has a solution. -/
theorem recFix_of_one (hM : Theory.Models M (theory₃ 1)) {lt st : Fm3} (hlt : lt.CF)
    (hst : st.CF) : RecFix M lt st :=
  fun trans wf loc => exists_fix hM hlt hst trans wf loc

end OneYBounds.ClassRec
