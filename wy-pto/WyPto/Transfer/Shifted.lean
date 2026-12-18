import WyPto.Transfer.Aligned

/-!
# Above the two distinguished slots the remaining coefficients agree
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)

variable {f : List Nat} {l d e j k : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {C K S T : Row} {it a : Item} {r : Ref} {x : Cell}

def LowEq (n : Nat) (S T : Row) : Prop := ∀ i, i < n → S.coeff i = T.coeff i

structure Shifted (p : Preparation f l) (ctx : Context) (d : Nat) (it : Item) : Prop where
  empty : topIn ctx.source ctx.rootColumn d it.source = none
  below : ∀ T, inRegion d it.target T = true → T < official p.lastTop.row
  back : ∀ T k, inRegion d it.target T = true → Origin p ctx T k →
    ∃ S, Source ctx S k ∧ inRegion d it.source S = true ∧ LowEq (d-1) S T
  forth : ∀ S T, inRegion d it.source S = true → Image p ctx S T →
    inRegion d it.target T = true ∧ LowEq (d-1) S T

theorem Shifted.child (g : Shifted p ctx (d+2) it)
    (hs : a.source = slot (d+2) it.source j)
    (ht : a.target = slot (d+2) it.target j) : Shifted p ctx (d+1) a := by
  refine ⟨CutPredMD.noRoot_slot (it := it) g.empty hs,?_,?_,?_⟩
  · intro T hT
    rw [ht] at hT
    exact g.below T (RowLaw.inRegion_of_slot hT)
  · intro T k hT ho
    rw [ht,RowLaw.inRegion_slot_iff] at hT
    obtain ⟨S,hsrc,hi,he⟩ := g.back T k hT.1 ho
    rw [hs]
    exact ⟨S,hsrc,RowLaw.inRegion_slot_iff.mpr ⟨hi,(he d (by omega)).trans hT.2⟩,
      fun i hi => he i (by omega)⟩
  · intro S T hS him
    rw [hs,RowLaw.inRegion_slot_iff] at hS
    obtain ⟨hi,he⟩ := g.forth S T hS.1 him
    rw [ht]
    exact ⟨RowLaw.inRegion_slot_iff.mpr ⟨hi,(he d (by omega)).symm.trans hS.2⟩,
      fun i hi => he i (by omega)⟩

structure Rise (p : Preparation f l) (ctx : Context) (d : Nat) (it : Item) (C K : Row) : Prop where
  action : ∃ e, Movement p ctx C K e ∧ d+1 ≤ e
  source : inRegion (d+2) it.source C = true
  target : inRegion (d+2) it.target K = true

theorem Rise.back (g : Rise p ctx d it C K) (ht : inRegion (d+2) it.target T = true)
    (hlt : K < T) (ho : Origin p ctx T k) :
    ∃ S, Source ctx S k ∧ inRegion (d+2) it.source S = true ∧ C < S ∧
      T = Row.lift C K S ∧ T.coeff d = K.coeff d + (S.coeff d - C.coeff d) := by
  obtain ⟨e,b,he⟩ := g.action
  have hj := same_band g.target ht
  have hT : Inside C e T := by
    refine ⟨b.le.trans_lt hlt,Row.jump_le_iff.mpr ?_⟩
    intro i hle
    rw [Row.jump_le_iff.mp b.jump _ hle,Row.jump_le_iff.mp hj i (by omega)]
  obtain ⟨S,hs,hcs,rfl⟩ := b.origin hT hlt ho
  have hj' := Row.jump_lift (t := K) (le_refl C) hcs.le
  rw [Row.lift_at_root] at hj'
  rw [hj'] at hj
  exact ⟨S,hs,band_of_jump g.source hj,hcs,rfl,Row.coeff_lift_at_or_above hcs.le hj⟩

private theorem slot_above (hi : inRegion (d+2) T K = true)
    (hj : K.coeff d < j) (ht : inRegion (d+1) (slot (d+2) T j) S = true) :
    K < S := by
  obtain ⟨h1,h2⟩ := RowLaw.inRegion_slot_iff.mp ht
  exact (RowLaw.lt_slot_of_inRegion hi hj).trans_le (RowLaw.slot_le_of_inRegion h1 h2.ge)

private theorem lift_low (h : C < S) (hj : C.coeff d < S.coeff d) (K : Row) :
    LowEq d S (Row.lift C K S) := by
  have hgt : d < Row.jump C S := lt_of_not_ge fun hle =>
    hj.ne (Row.jump_le_iff.mp hle d le_rfl)
  exact fun i hi => (Row.coeff_lift_low h.le (by omega)).symm

theorem Rise.shift (g : Rise p ctx d it C K) (h : MarkerContext p ctx)
    (hs : a.source = slot (d+2) it.source j) (ht : a.target = slot (d+2) it.target k)
    (hj : C.coeff d < j) (hk : k = K.coeff d + (j - C.coeff d)) :
    Shifted p ctx (d+1) a := by
  obtain ⟨e,b,he⟩ := g.action
  have hsource : ∀ S, inRegion (d+1) a.source S = true → Inside C e S := by
    intro S hi
    rw [hs] at hi
    exact ⟨slot_above g.source hj hi,(same_band g.source (RowLaw.inRegion_of_slot hi)).trans he⟩
  have htarget : ∀ T, inRegion (d+1) a.target T = true → K < T := by
    intro T hi
    rw [ht] at hi
    exact slot_above g.target (by omega) hi
  refine ⟨?_,?_,?_,?_⟩
  · cases hr : topIn ctx.source ctx.rootColumn (d+1) a.source with
    | none => rfl
    | some u =>
      obtain ⟨hm,hi,_⟩ := RowLaw.topIn_spec hr
      exact False.elim (b.no_root h (hsource _ hi) hm rfl)
  · intro T hi
    have hlt := htarget T hi
    rw [ht] at hi
    have hj' := same_band g.target (RowLaw.inRegion_of_slot hi)
    apply b.below h
    refine ⟨b.le.trans_lt hlt,Row.jump_le_iff.mpr ?_⟩
    intro i hle
    rw [Row.jump_le_iff.mp b.jump _ hle,Row.jump_le_iff.mp hj' i (by omega)]
  · intro T n hi ho
    have hl := htarget T hi
    rw [ht,RowLaw.inRegion_slot_iff] at hi
    obtain ⟨S,hz,hS,hcs,heq,hc⟩ := g.back hi.1 hl ho
    rw [hs]
    exact ⟨S,hz,RowLaw.inRegion_slot_iff.mpr ⟨hS,by omega⟩,
      by rw [heq]; exact lift_low (d := d) hcs (by omega) _⟩
  · intro S T hi him
    have hsi := hsource S hi
    rw [hs,RowLaw.inRegion_slot_iff] at hi
    have hj' := same_band g.source hi.1
    rw [b.image_eq hsi him,ht,RowLaw.inRegion_slot_iff]
    refine ⟨⟨band_of_jump g.target ?_,?_⟩,lift_low (d := d) hsi.1 (by omega) _⟩
    · have hle := Row.jump_lift (t := K) (le_refl C) hsi.1.le
      rw [Row.lift_at_root] at hle
      rwa [hle]
    rw [Row.coeff_lift_at_or_above hsi.1.le hj',hi.2,hk]

end WyPto.Cmp

#print axioms WyPto.Cmp.Rise.shift
