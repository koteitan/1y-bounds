import WyPto.Transfer.Partition

/-!
# Contiguous slots in every successful item step

Even in case 3, removing the bottom stages leaves a list of targets
numbered from zero. A single height bound therefore ensures coverage.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon

variable {d n h : Nat} {ctx : Context} {it : Item} {cs : List Item} {O : Oracles}

def SlotRange (d : Nat) (T : Row) (cs : List Item) : Prop :=
  ∀ j, j < cs.length ↔ ∃ a ∈ cs, a.target = slot (d+2) T j

private theorem slot_range {T : Row} {f : Nat → Item}
    (hf : ∀ j, (f j).target = slot (d+2) T j) (n : Nat) :
    SlotRange d T ((List.range n).map f) := by
  intro j
  simp only [List.length_map,List.length_range]
  constructor
  · intro hj
    exact ⟨_, List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩, hf j⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [hf] at he
    have h' := congrArg (fun r : Row => r.coeff d) he
    simp only [RowLaw.slot_coeff_at] at h'
    exact h' ▸ List.mem_range.mp hi

private theorem slot_range_cut {T : Row} {f : Nat → Item}
    (hf : ∀ j, (f j).target = slot (d+2) T (j-h)) (n : Nat) :
    SlotRange d T (((List.range n).filter fun i => decide (h ≤ i)).map f) := by
  by_cases hh : h ≤ n
  · have hr : (List.range n).filter (fun i => decide (h ≤ i)) = (List.range (n-h)).map (fun x => h+x) := by
      conv => lhs; rw [← Nat.add_sub_of_le hh, List.range_add]
      rw [List.filter_append, List.filter_eq_nil_iff.mpr ?_, List.nil_append,
        List.filter_eq_self.mpr ?_]
      all_goals simp [List.mem_range]
    rw [hr, List.map_map]
    apply slot_range
    intro i
    simp [hf]
  · rw [List.filter_eq_nil_iff.mpr ?_]
    · simp [SlotRange]
    · intro i hi
      rw [List.mem_range] at hi
      simp; omega

theorem child_slots (hc : childItemsO O ctx (d+2) it = .ok cs) : SlotRange d it.target cs := by
  unfold childItemsO at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases Except.ok.inj hc; simp [SlotRange]
  · split at hc
    · cases hc
    · split at hc
      · split at hc
        · cases hc
        · cases Except.ok.inj hc
          exact slot_range (fun _ => rfl) _
      · split at hc
        · split at hc
          · cases Except.ok.inj hc
            exact slot_range (fun _ => by split_ifs <;> rfl) _
          · cases Except.ok.inj hc
            exact slot_range_cut (fun _ => by split_ifs <;> rfl) _
        · split at hc
          · cases hc
          · split at hc
            · cases hc
            · split at hc
              · cases hc
              · cases Except.ok.inj hc
                exact slot_range (fun _ => by split_ifs <;> rfl) _

theorem child_covers_iff (hc : childItemsO O ctx (d+2) it = .ok cs) (z : Label) :
    (∃ a ∈ cs, region (d+1) a z = true) ↔
      region (d+2) it z = true ∧ z.1.coeff d < cs.length := by
  constructor
  · rintro ⟨a,ha,hz⟩
    obtain ⟨j,hj⟩ := (childItemsO_targets hc).1 _ ha
    rw [region,hj,RowLaw.inRegion_slot_iff] at hz
    exact ⟨hz.1, (child_slots hc _).mpr ⟨a,ha,by rw [hz.2,hj]⟩⟩
  · rintro ⟨hz,hlt⟩
    obtain ⟨a,ha,he⟩ := (child_slots hc _).mp hlt
    exact ⟨a,ha,by rw [region,he,RowLaw.inRegion_slot_iff]; exact ⟨hz,rfl⟩⟩

end WyPto.Cmp
#print axioms WyPto.Cmp.child_covers_iff
