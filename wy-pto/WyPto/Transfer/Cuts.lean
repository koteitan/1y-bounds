import WyPto.Transfer.Link

/-!
# Composing two rules that repeat parent numbers

A cut is the length of the output up to a given input prefix. On each
interval between consecutive cuts, the parent number is constant.
Composition of two copy rules composes these cuts and the two shifts.
-/

namespace WyPto.Chain

open WyPto.Cmp

namespace ParentScan

variable {xs ys zs : List Endpoint} {φ ψ Φ Ψ : Nat → Nat}
  {g h G H : List Endpoint → Nat} {i n : Nat}

def cut (g : List Endpoint → Nat) (xs : List Endpoint) (i : Nat) :=
  (repeatParents id g (xs.take i)).length

private theorem length_eq (φ : Nat → Nat) (g : List Endpoint → Nat) (xs : List Endpoint) :
    (repeatParents φ g xs).length = (repeatParents id g xs).length := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => simp only [repeatParents, List.length_cons, List.length_append,
      List.length_replicate, ih]

theorem cut_last (φ : Nat → Nat) (g : List Endpoint → Nat) (xs : List Endpoint) :
    cut g xs xs.length = (repeatParents φ g xs).length := by
  rw [cut, List.take_length, length_eq φ]

theorem cut_mono (g : List Endpoint → Nat) (xs : List Endpoint) : Monotone (cut g xs) := by
  intro i j hij
  unfold cut
  have ht : xs.take j = xs.take i ++ (xs.take j).drop i := by
    simpa only [List.take_take, min_eq_left hij] using (List.take_append_drop i (xs.take j)).symm
  conv => rhs; rw [ht, repeatParents_append, List.length_append]
  omega

theorem covers (f : Nat → Nat) (hf : f 0 = 0) {k : Nat} (hn : n < f k) :
    ∃ i, i < k ∧ f i ≤ n ∧ n < f (i+1) := by
  induction k with
  | zero => simp [hf] at hn
  | succ k ih =>
    by_cases h : n < f k
    · obtain ⟨i, hi, ht⟩ := ih h
      exact ⟨i, by omega, ht⟩
    · exact ⟨k, by omega, by omega, hn⟩

private theorem at_interval (φ : Nat → Nat) (hi : i < xs.length)
    (hl : cut g xs i ≤ n) (hu : n < cut g xs (i+1)) :
    (repeatParents φ g xs)[n]? = some (parentNumber φ xs[i]) := by
  have hlen : (repeatParents φ g (xs.take i)).length = cut g xs i := length_eq _ _ _
  have hh : n < cut g xs i + (g (xs.take i ++ [xs[i]]) + 1) := by
    unfold cut at hu ⊢
    rw [List.take_succ_eq_append_getElem hi, repeatParents_append] at hu
    simp only [repeatParents, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at hu
    omega
  have he : xs = xs.take i ++ xs[i] :: xs.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [he, repeatParents_append, repeatParents]
  rw [List.getElem?_append_right (by omega)]
  cases h : n - (repeatParents φ g (xs.take i)).length with
  | zero => rfl
  | succ k =>
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [List.length_replicate]; omega),
      List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), List.getElem_replicate]

/-- Relabel the parent columns, leaving the no-parent code unchanged. -/
def liftNumber (φ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => φ k + 1

theorem lift_parent (φ ψ : Nat → Nat) (x : Endpoint) :
    liftNumber φ (parentNumber ψ x) = parentNumber (φ ∘ ψ) x := by
  cases hx : x.2 <;> simp [parentNumber, hx, liftNumber]

theorem composed_at (hy : ys.map (parentNumber id) = repeatParents φ g xs)
    (hi : i < xs.length) (hl : cut G ys (cut g xs i) ≤ n)
    (hu : n < cut G ys (cut g xs (i+1))) (Φ : Nat → Nat) :
    (repeatParents Φ G ys)[n]? = some (parentNumber (Φ ∘ φ) xs[i]) := by
  obtain ⟨j, hj, hl', hu'⟩ := covers (cut G ys) rfl hu
  have hji : cut g xs i ≤ j := by
    by_contra hn
    have hh := cut_mono G ys (show j+1 ≤ cut g xs i by omega)
    omega
  have hylen : cut g xs xs.length = ys.length := by rw [cut_last φ, ← hy, List.length_map]
  have hjy : j < ys.length := by
    have hh := cut_mono g xs (show i+1 ≤ xs.length from hi)
    omega
  have he := at_interval φ hi hji hj
  rw [← hy, List.getElem?_map, List.getElem?_eq_getElem hjy, Option.map_some] at he
  rw [at_interval Φ hjy hl' hu', ← lift_parent, ← Option.some.inj he, lift_parent]
  rfl

/-- It suffices to check the number of cells through each source prefix.
The intermediate columns can have quite different lengths. -/
theorem compose_eq (hy : ys.map (parentNumber id) = repeatParents φ g xs)
    (hz : zs.map (parentNumber id) = repeatParents ψ h xs)
    (hφ : Φ ∘ φ = Ψ ∘ ψ)
    (hc : ∀ i, i ≤ xs.length → cut G ys (cut g xs i) = cut H zs (cut h xs i)) :
    repeatParents Φ G ys = repeatParents Ψ H zs := by
  have hend := hc _ le_rfl
  rw [cut_last φ, ← hy, List.length_map, cut_last ψ h xs, ← hz, List.length_map,
    cut_last Φ, cut_last Ψ] at hend
  apply List.ext_getElem?; intro n
  by_cases hn : n < (repeatParents Φ G ys).length
  · have hlast : n < cut G ys (cut g xs xs.length) := by
      rw [cut_last φ, ← hy, List.length_map, cut_last Φ]; exact hn
    obtain ⟨i, hi, hlo, hhi⟩ :=
      covers (fun i => cut G ys (cut g xs i)) rfl hlast
    rw [composed_at hy hi hlo hhi Φ, hφ]
    rw [hc i hi.le] at hlo
    rw [hc (i+1) hi] at hhi
    exact (composed_at hz hi hlo hhi Ψ).symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end ParentScan
end WyPto.Chain

#print axioms WyPto.Chain.ParentScan.compose_eq
