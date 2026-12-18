import WyPto.Transfer.Cuts

/-!
# Exact comparison of composed parent lists

Each input contributes a nonempty interval of equal parent numbers.
An internal cut between equal parent numbers cannot be recovered from
the output. At a change of parent number the cut is forced.
-/

namespace WyPto.Chain.ParentScan

open WyPto.Cmp

variable {xs ys zs : List Endpoint} {i j n : Nat} {f g : Nat → Nat}
    {φ ψ Φ Ψ : Nat → Nat}

/-- Prefix lengths that separate different parent numbers, plus the total. -/
def RunEnd (xs : List Endpoint) (k : Nat) : Prop :=
  k = xs.length ∨ ∃ i, k = i+1 ∧ ∃ hi : i+1 < xs.length,
    parentNumber id xs[i] ≠ parentNumber id xs[i+1]

theorem RunEnd.le (h : RunEnd xs i) : i ≤ xs.length := by
  rcases h with h | ⟨_, h, hi, _⟩ <;> omega

private theorem same_between (hi : i < xs.length) (hj : j < xs.length)
    (hij : i ≤ j) (h : ∀ k, i < k → k ≤ j → ¬ RunEnd xs k) :
    parentNumber id xs[i] = parentNumber id xs[j] := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hp := ih (by omega) (fun k hk hk' => h k hk (by omega))
    refine hp.trans ?_
    by_contra hn
    exact h (j+1) (by omega) le_rfl (.inr ⟨j, rfl, hj, hn⟩)

private theorem same_code (hφ : Function.Injective φ) (x y : Endpoint) :
    parentNumber φ x = parentNumber φ y ↔ parentNumber id x = parentNumber id y := by
  cases hx : x.2 <;> cases hy : y.2 <;> simp [parentNumber, hx, hy, hφ.eq_iff]

private structure Intervals (xs : List Endpoint) (φ f : Nat → Nat) (out : List Nat) : Prop where
  zero : f 0 = 0
  mono : Monotone f
  step : ∀ i, i < xs.length → f i < f (i+1)
  last : f xs.length = out.length
  atPos : ∀ i (hi : i < xs.length) n, f i ≤ n → n < f (i+1) →
    out[n]? = some (parentNumber φ xs[i])

private theorem cut_step (extra : List Endpoint → Nat) (hi : i < xs.length) :
    cut extra xs i < cut extra xs (i+1) := by
  unfold cut
  rw [List.take_succ_eq_append_getElem hi, repeatParents_append, List.length_append]
  simp [repeatParents]

private theorem intervals_of_copy {inner outer : List Endpoint → Nat}
    (hy : ys.map (parentNumber id) = repeatParents φ inner xs) (Φ : Nat → Nat) :
    Intervals xs (Φ ∘ φ) (fun i => cut outer ys (cut inner xs i)) (repeatParents Φ outer ys) := by
  have hlast : cut inner xs xs.length = ys.length := by rw [cut_last φ, ← hy, List.length_map]
  refine ⟨rfl, (cut_mono outer ys).comp (cut_mono inner xs), ?_, ?_, ?_⟩
  · intro i hi
    have h := cut_step inner hi
    have hm := cut_mono inner xs (show i+1 ≤ xs.length from hi)
    rw [hlast] at hm
    exact (cut_step outer (h.trans_le hm)).trans_le (cut_mono outer ys h)
  · rw [hlast, cut_last Φ]
  · intro i hi n hlo hhi
    exact composed_at hy hi hlo hhi Φ

variable {out out' : List Nat}

private theorem aligned (a : Intervals xs φ f out) (b : Intervals xs φ g out')
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j)
    (hn : n < f (i+1)) (hm : g j ≤ n)
    (hc : ∀ k, k ≤ j → RunEnd xs k → f k = g k) :
    parentNumber id xs[i] = parentNumber id xs[j] := by
  apply same_between hi hj hij
  intro k hk hk' he
  have h1 := a.mono (show i+1 ≤ k from hk)
  have h2 := b.mono hk'
  rw [hc k hk' he] at h1
  omega

private theorem force_cut (a : Intervals xs φ f out) (b : Intervals xs φ g out)
    (hφ : Function.Injective φ) (hi : i+1 < xs.length)
    (hd : parentNumber id xs[i] ≠ parentNumber id xs[i+1])
    (hc : ∀ k, k < i+1 → RunEnd xs k → f k = g k) :
    ¬ f (i+1) < g (i+1) := by
  intro hlt
  obtain ⟨j, hj, hl, hu⟩ := covers g b.zero hlt
  have hj' : j < xs.length := by omega
  have hji : j ≤ i := by omega
  have hs := aligned b a hj' (by omega : i < xs.length) hji hu
    (a.mono (Nat.le_succ i)) (fun k hk he => (hc k (by omega) he).symm)
  have he := (b.atPos j hj' _ hl hu).symm.trans (a.atPos _ hi _ le_rfl (a.step _ hi))
  exact hd (hs.symm.trans ((same_code hφ _ _).mp (Option.some.inj he)))

private theorem intervals_iff (a : Intervals xs φ f out) (b : Intervals xs φ g out')
    (hφ : Function.Injective φ) :
    out = out' ↔ ∀ k, RunEnd xs k → f k = g k := by
  constructor
  · rintro rfl k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rintro (rfl | ⟨i, rfl, hi, hd⟩)
      · exact a.last.trans b.last.symm
      · exact le_antisymm (le_of_not_gt (force_cut b a hφ hi hd
          (fun k hk he => (ih k hk he).symm))) (le_of_not_gt (force_cut a b hφ hi hd ih))
  · intro hc
    have he := hc _ (.inl rfl)
    apply List.ext_getElem?
    intro n
    by_cases hn : n < f xs.length
    · obtain ⟨i, hi, hl, hu⟩ := covers f a.zero hn
      obtain ⟨j, hj, hl', hu'⟩ := covers g b.zero (hn.trans_eq he)
      rw [a.atPos i hi n hl hu, b.atPos j hj n hl' hu', Option.some.injEq, same_code hφ]
      rcases le_total i j with hij | hji
      · exact aligned a b hi hj hij hu hl' (fun k _ => hc k)
      · exact (aligned b a hj hi hji hu' hl (fun k _ h => (hc k h).symm)).symm
    · rw [List.getElem?_eq_none (a.last ▸ le_of_not_gt hn),
        List.getElem?_eq_none ((he.trans b.last) ▸ le_of_not_gt hn)]

theorem compose_eq_iff_runs {g h G H : List Endpoint → Nat}
    (hy : ys.map (parentNumber id) = repeatParents φ g xs)
    (hz : zs.map (parentNumber id) = repeatParents ψ h xs)
    (hφ : Φ ∘ φ = Ψ ∘ ψ) (hinj : Function.Injective (Ψ ∘ ψ)) :
    repeatParents Φ G ys = repeatParents Ψ H zs ↔
    ∀ i, RunEnd xs i → cut G ys (cut g xs i) = cut H zs (cut h xs i) := by
  have a := intervals_of_copy (outer := G) hy Φ
  rw [hφ] at a
  exact intervals_iff a (intervals_of_copy hz Ψ) hinj

end WyPto.Chain.ParentScan

#print axioms WyPto.Chain.ParentScan.compose_eq_iff_runs
