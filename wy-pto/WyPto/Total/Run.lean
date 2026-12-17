import WyPto.Official.Build

/-!
# Runs that succeed

`Run x P` says that the computation `x` succeeds and its result satisfies `P`. This is the
total-correctness counterpart of wy-wo-por's `Recon.Ok` (which only constrains successful
results). The lemmas follow the shape of the program: `pure`, `bind`, `for` loops and `mapM`.
-/

namespace WyPto.Total

/-- `x` succeeds with a result satisfying `P`. -/
def Run {ε α : Type} (x : Except ε α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a

theorem run_pure {ε α : Type} {P : α → Prop} {a : α} (h : P a) : Run (pure a : Except ε α) P :=
  ⟨a, rfl, h⟩

theorem run_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {Q : α → Prop}
    {P : β → Prop} (hx : Run x Q) (hf : ∀ a, Q a → Run (f a) P) : Run (x >>= f) P := by
  obtain ⟨a, ha, hQ⟩ := hx
  obtain ⟨b, hb, hP⟩ := hf a hQ
  exact ⟨b, by rw [ha]; exact hb, hP⟩

theorem run_mono {ε α : Type} {x : Except ε α} {P Q : α → Prop} (h : Run x P)
    (hPQ : ∀ a, P a → Q a) : Run x Q := by
  obtain ⟨a, ha, hP⟩ := h
  exact ⟨a, ha, hPQ a hP⟩

theorem run_ok {ε α : Type} {x : Except ε α} {P : α → Prop} (h : Run x P) : ∃ a, x = .ok a :=
  let ⟨a, ha, _⟩ := h; ⟨a, ha⟩

/-- A `for` loop whose body always yields. The invariant may depend on the processed prefix. -/
theorem run_forIn {ε α β : Type} (I : List α → β → Prop) :
    ∀ (pre xs : List α) (init : β) (f : α → β → Except ε (ForInStep β)),
      I pre init →
      (∀ (p : List α) a, (∃ q, xs = p ++ a :: q) → ∀ b, I (pre ++ p) b →
        Run (f a b) (fun r => ∃ b', r = .yield b' ∧ I (pre ++ p ++ [a]) b')) →
      Run (forIn xs init f) (I (pre ++ xs))
  | pre, [], init, _, h0, _ => run_pure (by simpa using h0)
  | pre, a :: as, init, f, h0, hf => by
      rw [List.forIn_cons]
      refine run_bind (hf [] a ⟨as, rfl⟩ init (by simpa using h0)) ?_
      rintro r ⟨b', rfl, hb'⟩
      have := run_forIn I (pre ++ [a]) as b' f (by simpa using hb') (fun p a' ⟨q, hq⟩ b hb => by
        have := hf (a :: p) a' ⟨q, by rw [hq]; rfl⟩ b (by simpa using hb)
        simpa using this)
      simpa using this

end WyPto.Total
