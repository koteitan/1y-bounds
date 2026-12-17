import WyPto.Band.Descent
import WyPto.Official.Recon.FinalStageF
import OneYTruth.OmegaPTO
import OneYTruth.Gap

/-!
# The official ω-Y is bounded by the weak-magma ω-Y

`officialRank s` is the rank of `s` in the official expansion relation
(`t = s[n]` for a nonempty `s`), which is well-founded by
`OmegaY.Official.Recon.FinalStageF.wellFounded_step` (koteitan/wy-wo-por).

In a finite-band model `W : Bands (D + 1) 1 X` of Phyrion1343/WO-PTO-Lean, the descent of
`WyPto.Band.Descent` lowers the last label at every expansion, so the rank of a represented
sequence is at most the position of its last label plus one. A sequence of length two, such as a
seed `[1, n]`, is represented by the two endpoints of the initial relation of `W`. Hence the rank
of every seed is at most `μ(D+1, 1) ≤ scale(D+1) = b(D+2)`, which is below the order type of the
weak-magma ω-Y.
-/

namespace WyPto.Band

open OmegaY OmegaY.PTO Ordinal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

/-- One step of the official expansion: `t = s[n]` for a nonempty `s`. -/
abbrev OStep := OmegaY.Official.Descent.Step

theorem ostep_wf : WellFounded OStep := OmegaY.Official.Recon.FinalStageF.wellFounded_step

/-- The rank of a sequence in the official expansion relation. -/
noncomputable def officialRank (s : List Nat) : Ordinal.{0} := (ostep_wf.apply s).rank

theorem officialRank_le {s : List Nat} {β : Ordinal.{0}}
    (h : ∀ t, OStep t s → officialRank t < β) : officialRank s ≤ β := by
  unfold officialRank
  rw [Acc.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨t, ht⟩
  exact Order.succ_le_of_lt (h t ht)

theorem officialRank_lt {s t : List Nat} (h : OStep t s) : officialRank t < officialRank s :=
  Acc.rank_lt_of_rel _ h

/-- The splice classification for every nonempty sequence (wy-wo-por, no hypothesis). -/
theorem classificationHoldsNE : OmegaY.Official.Reconstruction.ClassificationHoldsNE :=
  OmegaY.Official.Reconstruction.classificationHoldsNE_of_parts
    (OmegaY.Official.Classification.degreeAndAtomsHold_of_open
      OmegaY.Official.Recon.FinalStageF.blockReconstruction
      OmegaY.Official.Classification.ControlProof.controlDominates
      OmegaY.Official.Recon.FinalStageF.keyLeRest)

theorem atomsOf_wellFormed (s : List Nat) (D : Nat) :
    ∀ a ∈ OmegaY.Official.Reserve.atomsOf s D,
      OmegaY.Official.Reserve.wellFormed D s.length a = true := by
  intro a ha
  unfold OmegaY.Official.Reserve.atomsOf at ha
  split at ha
  · rename_i M hM
    have := OmegaY.Official.Reserve.atoms_wellFormed (Canonical.build_valid_of_success hM) D a ha
    rwa [Canonical.build_size hM] at this
  · simp at ha

section Model

variable {X : Type} [LinearOrder X]

/-- The labels `p < E` of the initial relation. -/
def twoLabels {D : Nat} (W : Bands (D + 1) 1 X) (n : Nat) (i : Fin n) : X :=
  if i.val = 0 then W.p else W.E

theorem twoLabels_mono {D : Nat} (W : Bands (D + 1) 1 X) {n : Nat} (hn : n = 2) :
    StrictMono (twoLabels W n) := by
  intro i j hij
  have hi : i.val < 2 := by have := i.isLt; omega
  have hj : j.val < 2 := by have := j.isLt; omega
  have hij' : i.val < j.val := hij
  have h0 : i.val = 0 := by omega
  have h1 : ¬ j.val = 0 := by omega
  simp only [twoLabels, h0, h1, if_true, if_false]
  exact W.lt

/-- A sequence of length two is represented by the endpoints of the initial relation. -/
def repTwo {D : Nat} (W : Bands (D + 1) 1 X) (s : List Nat) (hs : s.length = 2) :
    Descent.Rep W s where
  f := twoLabels W s.length
  mono := twoLabels_mono W hs
  holds := by
    intro e he
    obtain ⟨a, ha, hp, hc, hk⟩ := Descent.mem_typedAtoms he
    obtain ⟨_, _, hB⟩ := OmegaY.Official.Descent.wellFormed_spec (atomsOf_wellFormed s D a ha)
    have hS := atomsOf_sorted s D a ha
    have hpc : e.parent.val < e.child.val := e.parent_lt_child
    have hcl : e.child.val < 2 := by have := e.child.isLt; omega
    have h0 : e.parent.val = 0 := by omega
    have h1 : ¬ e.child.val = 0 := by omega
    have hF := fits_of_tfit (Descent.tfit_of_raw hS hB hk hp) (twoLabels_mono W hs)
    unfold Holds
    have hpE : twoLabels W s.length e.parent = W.p := by simp [twoLabels, h0]
    have hcE : twoLabels W s.length e.child = W.E := by simp [twoLabels, h1]
    rw [hpE] at hF
    rw [hpE, hcE]
    exact W.weaken (W.initial 0 (by norm_num)) hF (le_high _)

variable [WellFoundedLT X]

/-- The rank of a represented sequence is at most the position of its last label, plus one. -/
theorem rank_le_label {D : Nat} (W : Bands (D + 1) 1 X) (s : List Nat) :
    OmegaY.Official.Descent.DegreeOK s D → ∀ (rep : Descent.Rep W s) (hs : s ≠ []),
      officialRank s ≤ Order.succ (typein ((· < ·) : X → X → Prop)
        (rep.f ⟨s.length - 1, by have := List.length_pos_iff.mpr hs; omega⟩)) := by
  induction s using ostep_wf.induction with
  | _ s ih =>
  intro hdeg rep hs
  apply officialRank_le
  intro t ht
  obtain ⟨_, n, hrun⟩ := ht
  have hcls := classificationHoldsNE s n D hs hdeg
  obtain ⟨new, hnew⟩ := Descent.descent hs hrun hcls rep
  have hdegt := OmegaY.Official.Descent.degreeOK_of_classified hrun hcls
  rw [Order.lt_succ_iff]
  by_cases ht0 : t = []
  · subst ht0
    have h0 : officialRank [] ≤ 0 :=
      officialRank_le (fun t' h => by obtain ⟨hne, _⟩ := h; exact absurd rfl hne)
    exact h0.trans zero_le
  · refine le_trans (ih t ⟨hs, n, hrun⟩ hdegt new ht0) (Order.succ_le_of_lt ?_)
    exact (typein_lt_typein _).mpr (hnew _)

end Model

/-- A sequence of length two whose mountain has degrees at most `D` has rank at most
`μ(D+1, 1)`. -/
theorem rank_le_mu {D : Nat} (s : List Nat) (hs : s.length = 2)
    (hdeg : OmegaY.Official.Descent.DegreeOK s D) : officialRank s ≤ mu (D + 1) 1 := by
  obtain ⟨X, o, w, c, ⟨W⟩, e⟩ := (minimum (D + 1) 1).1
  rw [← e]
  have hne : s ≠ [] := by intro h; simp [h] at hs
  exact (rank_le_label W s hdeg (repTwo W s hs) hne).trans
    (Order.succ_le_of_lt (typein_lt_type _ _))

/-- Every official seed `[1, n]` has rank below the order type of the weak-magma ω-Y. -/
theorem seed_rank_lt (n : Nat) : officialRank [1, n] < omegaType := by
  let D := OmegaY.Official.Reserve.dimOf [1, n]
  have h1 : officialRank [1, n] ≤ mu (D + 1) 1 :=
    rank_le_mu [1, n] rfl (OmegaY.Official.Descent.degreeOK_dimOf _)
  have h2 : mu (D + 1) 1 ≤ scale (D + 1) := (scale_lub _).1 ⟨0, rfl⟩
  rw [Final.scale_eq seven] at h2
  exact lt_of_le_of_lt (h1.trans h2) (rho_lt (root _))

/-- **The official ω-Y is at most the weak-magma ω-Y**: the supremum of the ranks of the
official seeds is at most the order type of the weak-magma ω-Y, which is the WO proof-theoretic
ordinal of `ACA₀` plus the finite-band reflection schemes (WO-PTO-Lean, `omega_exact`). -/
theorem official_le_weak : (⨆ n : Nat, officialRank [1, n]) ≤ omegaType :=
  Ordinal.iSup_le fun n => (seed_rank_lt n).le

theorem official_le_pto : (⨆ n : Nat, officialRank [1, n]) ≤ woPTO aca₀ unionTheory :=
  official_le_weak.trans_eq omega_exact.2

/-- The same bound by the finite thin Gap theories `G k` of WO-PTO-Lean (`positive_sup`). -/
theorem official_le_gap :
    (⨆ n : Nat, officialRank [1, n]) ≤
      ⨆ k : {k : ℕ // 0 < k}, OmegaY.PTO.Gap.Original.G k.val k.property :=
  official_le_weak.trans_eq OmegaY.PTO.Gap.Original.positive_sup.symm

end WyPto.Band

#print axioms WyPto.Band.official_le_weak
#print axioms WyPto.Band.official_le_pto
#print axioms WyPto.Band.official_le_gap
