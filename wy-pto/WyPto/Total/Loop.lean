import WyPto.Total.Run
import WyPto.Official.Reconstruction

/-!
# The loop of the official expansion

`Official.expandDiagram` copies the columns of block `i = 0, …, n` one at a time. Before the
column `x` of block `i` is made, the output has exactly `x + w i` columns (`misplacedFill` never
fires). So the whole expansion succeeds as soon as every call of `copyColumn` succeeds, under an
invariant `G` of the output chosen by the caller.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official

/-- The number of columns of the output before block `i` (for `i ≤ copies`). -/
def sizeBefore (x0 cr i : Nat) : Nat := if i = 0 then x0 else cr + 1 + (x0 - cr) * i

/-- The first source column of block `i`. -/
def blockStart (x0 cr i : Nat) : Nat := if i = 0 then x0 else cr + 1

theorem blockColumns_getElem {cr x0 copies i : Nat} {p : List Nat} {x : Nat} {q : List Nat}
    (h : blockColumns cr x0 copies i = p ++ x :: q) : x = blockStart x0 cr i + p.length := by
  have hx : (blockColumns cr x0 copies i)[p.length]? = some x := by simp [h]
  unfold blockColumns at hx
  unfold blockStart
  split at hx
  · rename_i hi
    simp only [hi, if_true]
    cases p with
    | nil => simpa using hx.symm
    | cons a p => simp at hx
  · rename_i hi
    simp only [hi, if_false]
    rw [List.getElem?_range'] at hx
    · simp only [Nat.mul_one, Option.some.injEq] at hx
      omega
    · by_contra hn
      rw [List.getElem?_eq_none (by simp; omega)] at hx
      cases hx

theorem blockColumns_length (cr x0 copies i : Nat) :
    (blockColumns cr x0 copies i).length =
      if i = 0 then 1 else if i < copies then x0 - cr else x0 - cr - 1 := by
  unfold blockColumns
  split <;> simp

theorem range_prefix {n i : Nat} {p q : List Nat} (h : List.range n = p ++ i :: q) :
    i = p.length ∧ i < n := by
  have hlen : n = p.length + 1 + q.length := by
    have := congrArg List.length h
    simp at this
    omega
  have hx : (List.range n)[p.length]? = some i := by simp [h]
  rw [List.getElem?_range (by omega)] at hx
  exact ⟨(Option.some.inj hx).symm, by have := Option.some.inj hx; omega⟩

/-- **Reduction to single columns.** If every column of every block can be made, keeping an
invariant `G` of the output, then `expandDiagram` succeeds with a result satisfying `G`. -/
theorem expandDiagram_run {s : List Nat} {M : Mountain} (hb : Canonical.build s = .ok M)
    (copies : Nat) (G : Mountain → Prop)
    (hpop : ∀ (t : Cell), (M.size - 1) < M.size → M[M.size - 1]?.bind (·.back?) = some t →
      (official t.row = 0 ∨ copies = 0) → G M.pop)
    (hstep : ∀ (t : Cell) (root : Ref), M[M.size - 1]?.bind (·.back?) = some t →
      t.left = some root → official t.row ≠ 0 → copies ≠ 0 → root.column < M.size - 1 →
      G (M.extract 0 (M.size - 1)) ∧
      ∀ i, i ≤ copies → ∀ x ∈ blockColumns root.column (M.size - 1) copies i, ∀ R, G R →
        R.size = x + (M.size - 1 - root.column) * i →
        Run (copyColumn ⟨M, R, x, i, root.column, M.size - 1 - root.column, M.size - 1⟩
          (official t.row)) (fun col => G (R.push col)))
    (hne : s ≠ []) (hV : MountainValid M) :
    Run (Official.expandDiagram s copies) G := by
  have hsz : M.size = s.length := build_size hb
  have hpos : 0 < M.size := by
    rw [hsz]; exact List.length_pos_iff.mpr hne
  -- the last column and its top
  have hx0 : M.size - 1 < M.size := by omega
  have hCV := hV (M.size - 1) hx0
  have h2 := hCV.size_ge_two
  set t := M[M.size - 1][M[M.size - 1].size - 1]'(by omega) with ht
  have hback : M[M.size - 1].back? = some t := by
    rw [Array.back?_eq_getElem?]
    exact Array.getElem?_eq_getElem _
  have htop : M[M.size - 1]?.bind (·.back?) = some t := by
    rw [Array.getElem?_eq_getElem hx0]; simpa using hback
  unfold Official.expandDiagram
  refine run_bind (Q := fun M' => M' = M) (by rw [hb]; exact ⟨M, rfl, rfl⟩) ?_
  intro M' hM'
  rw [hM']
  have hsE : s.isEmpty = false := by simpa using hne
  simp only [hsE, Bool.false_eq_true, if_false]
  refine run_bind (Q := fun c => c = M[M.size - 1]) ⟨M[M.size - 1], by
    simp [liftE, Expansion.columnAt, Array.getElem?_eq_getElem hx0, Except.mapError], rfl⟩ ?_
  rintro _ rfl
  refine run_bind (Q := fun c => c = t) ⟨t, by
    simp [liftE, Expansion.top, hback, Except.mapError], rfl⟩ ?_
  rintro _ rfl
  split
  · rename_i hc
    exact run_pure (hpop t hx0 htop hc)
  · rename_i hc
    push_neg at hc
    obtain ⟨hτ, hcop⟩ := hc
    -- the last column is not the first one: otherwise `s = [1]` and the top is the bottom
    have hx0pos : 0 < M.size - 1 := by
      by_contra h0
      have h1 : M.size = 1 := by omega
      have hs1 : s.length = 1 := by rw [← hsz]; exact h1
      obtain ⟨a, rfl⟩ : ∃ a, s = [a] := List.length_eq_one_iff.mp hs1
      have ha : a = 1 := by
        rcases Nat.lt_or_ge a 1 with h | h
        · have : a = 0 := by omega
          subst this; simp [Canonical.build] at hb
        rcases Nat.lt_or_ge 1 a with h' | h'
        · have : Canonical.build [a] = .error .invalidInput := by
            unfold Canonical.build; split <;> simp_all
          rw [this] at hb; cases hb
        omega
      subst ha
      have hM : M = #[#[Canonical.phantom, ⟨1, 1, none⟩]] := by
        have : Canonical.build [1] = .ok #[#[Canonical.phantom, ⟨1, 1, none⟩]] := by decide
        rw [this] at hb; exact (Except.ok.inj hb).symm
      subst hM
      exact hτ (by simp [t, official, isFinite, len]; decide)
    have hti : M[M.size - 1].size - 1 < M[M.size - 1].size := by omega
    obtain ⟨root, hroot⟩ : ∃ root, t.left = some root :=
      hCV.stored_exists _ t (Array.getElem?_eq_getElem hti) (by omega) hx0pos
    have hcr : root.column < M.size - 1 :=
      (hCV.stored_valid _ t root (Array.getElem?_eq_getElem hti) hroot).1
    refine run_bind (Q := fun r => r = root) ⟨root, by
      simp [liftE, Expansion.leftOf, hroot, Except.mapError], rfl⟩ ?_
    intro r hr
    rw [hr]
    rw [if_neg (not_not.mpr hcr)]
    obtain ⟨hG0, hS⟩ := hstep t root htop hroot hτ hcop hcr
    set x0 := M.size - 1 with hx0def
    set cr := root.column with hcrdef
    refine run_bind (Q := G) ?_ (fun R hR => run_pure hR)
    refine run_mono (run_forIn
      (fun p R => G R ∧ (p.length ≤ copies → R.size = sizeBefore x0 cr p.length)) []
      (List.range (copies + 1)) _ _ ⟨hG0, fun _ => by simp [sizeBefore, x0]⟩ ?_) (fun R h => h.1)
    rintro p i ⟨q, hq⟩ R ⟨hGR, hRs⟩
    simp only [List.nil_append] at hRs ⊢
    obtain ⟨hip, hic⟩ := range_prefix hq
    have hRs' : R.size = sizeBefore x0 cr i := by rw [hip]; exact hRs (by omega)
    refine run_bind (Q := fun R' => G R' ∧ (i < copies → R'.size = sizeBefore x0 cr (i + 1)))
      ?_ (fun R' h => run_pure ⟨R', rfl, h.1, fun hl => by
        simp only [List.length_append, List.length_singleton] at hl ⊢
        rw [← hip]; exact h.2 (by omega)⟩)
    have hw : x0 - cr = x0 - cr := rfl
    refine run_mono (run_forIn
      (fun p' R' => G R' ∧ R'.size = blockStart x0 cr i + p'.length + (x0 - cr) * i) []
      (blockColumns cr x0 copies i) _ _ ⟨hGR, by
        rw [hRs']; by_cases h0 : i = 0 <;> simp [sizeBefore, blockStart, h0]⟩ ?_)
      (fun R' h => ⟨h.1, fun hl => by
        rw [h.2, List.nil_append, blockColumns_length]
        by_cases h0 : i = 0
        · simp [sizeBefore, blockStart, h0]; omega
        · have h1 : i + 1 ≠ 0 := by omega
          simp only [sizeBefore, blockStart, h0, h1, hl, if_false, if_true]
          rw [Nat.mul_succ]; omega⟩)
    rintro p' x ⟨q', hq'⟩ R' ⟨hGR', hR's⟩
    simp only [List.nil_append] at hR's ⊢
    have hxp := blockColumns_getElem hq'
    have hsize : R'.size = x + (x0 - cr) * i := by rw [hR's, hxp]
    have hmem : x ∈ blockColumns cr x0 copies i := by rw [hq']; simp
    simp only [hsize, ne_eq, not_true_eq_false, if_false]
    refine run_bind (hS i (by omega) x hmem R' hGR' hsize) (fun col hcol => run_pure
      ⟨_, rfl, hcol, by simp only [Array.size_push, hR's, List.length_append,
        List.length_singleton]; omega⟩)

/-- Reading the bottom values succeeds when every column has a real node. -/
theorem valuesOf_run {R : Mountain} (h : ∀ col ∈ R.toList, 1 < col.size) :
    ∃ out, Expansion.valuesOf R = .ok out := by
  unfold Expansion.valuesOf
  have : ∀ (cols : List Column), (∀ col ∈ cols, 1 < col.size) →
      ∃ out, cols.mapM (fun column => match column[1]? with
        | some bottom => (.ok bottom.value : Expansion.Result Nat)
        | none => .error .missingNode) = .ok out := by
    intro cols hcols
    induction cols with
    | nil => exact ⟨[], rfl⟩
    | cons c cs ih =>
        obtain ⟨out, hout⟩ := ih (fun col hc => hcols col (List.mem_cons_of_mem _ hc))
        have hc := hcols c List.mem_cons_self
        refine ⟨c[1].value :: out, ?_⟩
        rw [List.mapM_cons, Array.getElem?_eq_getElem hc]
        simp [hout]
  exact this _ h

/-- **The official expansion succeeds** as soon as the diagram does, with columns that all have
a real node. -/
theorem expand_of_diagram {s : List Nat} {n : Nat}
    (h : Run (Official.expandDiagram s n) (fun R => ∀ col ∈ R.toList, 1 < col.size)) :
    ∃ out, Official.expand s n = .ok out := by
  obtain ⟨R, hR, hcols⟩ := h
  obtain ⟨out, hout⟩ := valuesOf_run hcols
  refine ⟨out, ?_⟩
  unfold Official.expand
  rw [hR]
  simp [liftE, hout, bind, Except.bind, Except.mapError, pure, Except.pure]

theorem expandDiagram_nil (n : Nat) : Official.expandDiagram [] n = .ok #[] := by
  unfold Official.expandDiagram
  rfl

end WyPto.Total

#print axioms WyPto.Total.expandDiagram_run
#print axioms WyPto.Total.expand_of_diagram
