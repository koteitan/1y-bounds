import OmegaY.Canonical.Build

/-!
# Searches at thresholds `T` and `T + 1` (41-lean, plan for `HypTieD1`, step 1)

The search at threshold `T + 1` stops at the first candidate of value in `(0, T]`. If that value
is below `T`, the search at threshold `T` stops at the same candidate. If it equals `T`, the
search at threshold `T` passes this candidate and goes on from it.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical

theorem findParentAux_succ_lt {D : Mountain} {T : Nat} :
    ∀ (n : Nat) (cur r : Ref) (rc : Cell), findParentAux D (T + 1) n cur = .ok r →
      cellAt D r = .ok rc → rc.value < T → findParentAux D T n cur = .ok r := by
  intro n
  induction n with
  | zero => intro cur r rc h; simp [findParentAux] at h
  | succ n ih =>
    intro cur r rc h hrc hlt
    simp only [findParentAux] at h ⊢
    cases hn : nextCandidate D cur with
    | error e => rw [hn] at h; simp [bind, Except.bind] at h
    | ok cand =>
      rw [hn] at h
      simp only [bind, Except.bind] at h ⊢
      cases hc : cellAt D cand with
      | error e => rw [hc] at h; simp at h
      | ok cell =>
        rw [hc] at h
        simp only at h ⊢
        by_cases h1 : 0 < cell.value ∧ cell.value < T + 1
        · rw [if_pos h1] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          rw [hc] at hrc
          obtain rfl := Except.ok.inj hrc
          rw [if_pos ⟨h1.1, hlt⟩]
          rfl
        · rw [if_neg h1] at h
          have h2 : ¬ (0 < cell.value ∧ cell.value < T) := fun h2 => h1 ⟨h2.1, by omega⟩
          rw [if_neg h2]
          exact ih cand r rc h hrc hlt

theorem findParentAux_succ_eq {D : Mountain} {T : Nat} :
    ∀ (n : Nat) (cur r : Ref) (rc : Cell), findParentAux D (T + 1) n cur = .ok r →
      cellAt D r = .ok rc → rc.value = T →
      ∃ m, m < n ∧ findParentAux D T n cur = findParentAux D T m r := by
  intro n
  induction n with
  | zero => intro cur r rc h; simp [findParentAux] at h
  | succ n ih =>
    intro cur r rc h hrc heq
    simp only [findParentAux] at h
    cases hn : nextCandidate D cur with
    | error e => rw [hn] at h; simp [bind, Except.bind] at h
    | ok cand =>
      rw [hn] at h
      simp only [bind, Except.bind] at h
      cases hc : cellAt D cand with
      | error e => rw [hc] at h; simp at h
      | ok cell =>
        rw [hc] at h
        simp only at h
        by_cases h1 : 0 < cell.value ∧ cell.value < T + 1
        · rw [if_pos h1] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          rw [hc] at hrc
          obtain rfl := Except.ok.inj hrc
          refine ⟨n, Nat.lt_succ_self n, ?_⟩
          simp only [findParentAux, hn, hc, bind, Except.bind]
          rw [if_neg (by omega)]
        · rw [if_neg h1] at h
          obtain ⟨m, hm, hm'⟩ := ih cand r rc h hrc heq
          refine ⟨m, by omega, ?_⟩
          have h2 : ¬ (0 < cell.value ∧ cell.value < T) := fun h2 => h1 ⟨h2.1, by omega⟩
          simp only [findParentAux, hn, hc, bind, Except.bind]
          rw [if_neg h2]
          exact hm'

end WyPto.Mountain

#print axioms WyPto.Mountain.findParentAux_succ_lt
#print axioms WyPto.Mountain.findParentAux_succ_eq
