import WyPto.Transfer.RunCuts
import WyPto.Transfer.TieBound

/-!
# Comparing insertions by parent column

Above the phantom, stored parent columns are nonincreasing. Indeed
the father search from a real node starts in its stored column, and
all later fathers lie weakly to the left. Repeating entries and
shifting columns preserves this order. Thus multiplicities alone
determine each output, and the contribution of the original column
cancels between the two routes.
-/

namespace WyPto.Chain.ParentScan

open OmegaY OmegaY.Canonical OmegaY.Geometry WyPto.Cmp

/-- The code for no parent precedes all positive parent codes. -/
def Before (x y : Nat) : Prop := x = 0 ∨ (0 < y ∧ y ≤ x)

private theorem before_refl (x : Nat) : Before x x := by unfold Before; omega

private theorem column_order {A : Mountain} {col : Nat} {c : Column}
    (hv : MountainValid A) (hN : (Frame.ofMountain A).Normal)
    (hcol : 0 < col) (hc : A[col]? = some c)
    {φ : Nat → Nat} (hφ : StrictMono φ) :
    ((c.toList.map RL).map (parentNumber φ)).Pairwise Before := by
  obtain ⟨hc', he⟩ := Array.getElem?_eq_some_iff.mp hc
  subst c
  have cv := hv col hc'
  let F := Frame.ofMountain A
  rw [List.map_map, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.length_toList] at hi hj
  simp only [Function.comp_apply, Array.getElem_toList]
  by_cases h0 : i = 0
  · subst i
    have hp := cv.phantom
    rw [Array.getElem?_eq_getElem hi] at hp
    left
    rw [Option.some.inj hp]
    rfl
  let x : F.Node := ⟨⟨col,hc'⟩, ⟨i,hi⟩⟩
  let y : F.Node := ⟨⟨col,hc'⟩, ⟨j,hj⟩⟩
  have hr : Frame.Real x := Nat.pos_of_ne_zero h0
  have hjr : Frame.Real y := Nat.zero_lt_of_lt hij
  obtain ⟨q, hq⟩ := Frame.Q_exists_of_left hN.toOrdered (u := y)
    (cv.stored_exists j _ (Array.getElem?_eq_getElem hj) hjr hcol)
  obtain ⟨p, hp, hqp⟩ := parent_bound_of_candidate hN hq le_rfl (a := x) rfl hr hij
  obtain ⟨a, ha, hit⟩ := (Frame.P_iff hN.toOrdered).mp hp
  have hqa := hqp.trans (hit.column_le hN.toOrdered)
  obtain ⟨u, hu, _, _, hau, _⟩ := Frame.Q_spec hN.toOrdered ha
  obtain ⟨v, hv, _, _, hqv, _⟩ := Frame.Q_spec hN.toOrdered hq
  rw [hau, hqv] at hqa
  change Before (parentNumber φ (RL (F.cell x))) (parentNumber φ (RL (F.cell y)))
  dsimp only [RL, parentNumber]
  rw [hu, hv]
  exact .inr ⟨Nat.succ_pos _, Nat.succ_le_succ (hφ.monotone hqa)⟩

variable {xs ys zs : List Endpoint} {φ ψ Φ Ψ : Nat → Nat}
  {g h G H : List Endpoint → Nat}

theorem mem_repeat {n : Nat} (hn : n ∈ repeatParents φ g xs) :
    n ∈ xs.map (parentNumber φ) := by
  induction xs generalizing g with
  | nil => cases hn
  | cons x xs ih =>
    simp only [repeatParents, List.mem_cons, List.mem_append, List.mem_replicate] at hn
    rw [List.map_cons, List.mem_cons]
    rcases hn with rfl | ⟨_, rfl⟩ | hn
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (ih hn)

private theorem repeat_order (h : (xs.map (parentNumber φ)).Pairwise Before)
    (g : List Endpoint → Nat) : (repeatParents φ g xs).Pairwise Before := by
  induction xs generalizing g with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    rw [repeatParents, ← List.cons_append, ← List.replicate_succ, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (.inr (before_refl _)), ih h.2 _, ?_⟩
    intro a ha b hb
    rw [(List.mem_replicate.mp ha).2]
    exact h.1 b (mem_repeat hb)

theorem second_labels (hy : ys.map (parentNumber id) = repeatParents φ g xs)
    (Φ : Nat → Nat) :
    ys.map (parentNumber Φ) = repeatParents (Φ ∘ φ) g xs := by
  have he : ys.map (parentNumber Φ) = (ys.map (parentNumber id)).map (liftNumber Φ) := by
    simp only [List.map_map, Function.comp_def, lift_parent, id_eq]
  rw [he, hy]
  clear he hy
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [repeatParents, List.map_cons, List.map_append, List.map_replicate, lift_parent, ih]

/-- Only extra copies, grouped by their final parent code. -/
def insertedCount (φ : Nat → Nat) (g : List Endpoint → Nat) (k : Nat) :
    List Endpoint → Nat
  | [] => 0
  | x :: xs => (if parentNumber φ x = k then g [x] else 0) +
      insertedCount φ (fun t => g (x :: t)) k xs

theorem repeat_count (φ : Nat → Nat) (g : List Endpoint → Nat) (k : Nat) (xs : List Endpoint) :
    (repeatParents φ g xs).count k =
      (xs.map (parentNumber φ)).count k + insertedCount φ g k xs := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [repeatParents, List.count_cons, List.count_append, List.count_replicate,
      List.map_cons, insertedCount, beq_iff_eq, ih]
    omega

theorem compose_eq_iff_inserted {A : Mountain} {col : Nat} {c : Column}
    (hv : MountainValid A) (hN : (Frame.ofMountain A).Normal)
    (hcol : 0 < col) (hc : A[col]? = some c)
    (hy : ys.map (parentNumber id) = repeatParents φ g (c.toList.map RL))
    (hz : zs.map (parentNumber id) = repeatParents ψ h (c.toList.map RL))
    (hφ : Φ ∘ φ = Ψ ∘ ψ) (hmono : StrictMono (Ψ ∘ ψ)) :
    repeatParents Φ G ys = repeatParents Ψ H zs ↔
    ∀ k, insertedCount (Ψ ∘ ψ) g k (c.toList.map RL) + insertedCount Φ G k ys =
      insertedCount (Ψ ∘ ψ) h k (c.toList.map RL) + insertedCount Ψ H k zs := by
  have ho := column_order hv hN hcol hc hmono
  have hy' := second_labels hy Φ
  rw [hφ] at hy'
  have hz' := second_labels hz Ψ
  have ha := repeat_order (show (ys.map (parentNumber Φ)).Pairwise Before by
    rw [hy']; exact repeat_order ho _) G
  have hb := repeat_order (show (zs.map (parentNumber Ψ)).Pairwise Before by
    rw [hz']; exact repeat_order ho _) H
  have hperm : repeatParents Φ G ys = repeatParents Ψ H zs ↔
      (repeatParents Φ G ys).Perm (repeatParents Ψ H zs) :=
    ⟨fun h => h ▸ List.Perm.refl _, List.Perm.eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => by unfold Before at *; omega) ha hb⟩
  rw [hperm, List.perm_iff_count]
  apply forall_congr'
  intro k
  rw [repeat_count, repeat_count Ψ, hy', hz', repeat_count, repeat_count, Nat.add_assoc,
    Nat.add_assoc, Nat.add_left_cancel_iff]

end WyPto.Chain.ParentScan

#print axioms WyPto.Chain.ParentScan.compose_eq_iff_inserted
