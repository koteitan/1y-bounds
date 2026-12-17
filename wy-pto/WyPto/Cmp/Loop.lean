import WyPto.Cmp.EmitCmp
import WyPto.Official.Reconstruction

/-!
# The loop of the program with oracles

`expandDiagramO O` copies the columns of block `i = 0, …, n` one at a time. In a successful run,
column `X ≥ x₀` of the output is `copyColumnO O ctx τ`, where `ctx` reads the output left of `X`
and the source column `x` and block `i` are determined by `X` (`blockOf`). The branch taken, the
data `M, t, root`, and the number of columns do not depend on the oracles. Hence two runs with
different oracles agree up to their first differing column `X`, and there both columns are made
from the same context (`diagramO_first_diff`).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Official.Reconstruction (bind_ok liftE_ok mapError_ok forIn_sum forIn_invariant)

/-! ## Arrays -/

private theorem extract_push_size' (R : Mountain) (col : Column) :
    (R.push col).extract 0 R.size = R := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_push] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_push_lt (by omega)]
    simp

private theorem extract_push_lt' (R : Mountain) (col : Column) {c : Nat} (hc : c < R.size) :
    (R.push col).extract 0 c = R.extract 0 c := by
  apply Array.ext
  · simp
    omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_push] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_push_lt (by omega)]

/-! ## The block of an output column -/

/-- The block of output column `X` (block `0` is the single column `x₀`). -/
def blockOf (cr x0 X : Nat) : Nat := if X ≤ x0 then 0 else (X - x0 - 1) / (x0 - cr) + 1

theorem blockOf_spec {cr x0 copies i x : Nat} (hcr : cr < x0)
    (hx : x ∈ blockColumns cr x0 copies i) : blockOf cr x0 (x + (x0 - cr) * i) = i := by
  unfold blockColumns at hx
  split at hx
  · rename_i hi
    subst hi
    simp only [List.mem_singleton] at hx
    subst hx
    simp [blockOf]
  · rename_i hi
    rw [List.mem_range'_1] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxle : x ≤ x0 := by split at hx2 <;> omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hw : 0 < x0 - cr := by omega
    have hmul : (x0 - cr) * (j + 1) = (x0 - cr) * j + (x0 - cr) := Nat.mul_succ _ _
    have hgt : ¬ x + (x0 - cr) * (j + 1) ≤ x0 := by
      rw [hmul]; omega
    simp only [blockOf, hgt, if_false]
    have he : x + (x0 - cr) * (j + 1) - x0 - 1 = (x - cr - 1) + (x0 - cr) * j := by
      rw [hmul]; omega
    rw [he, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega)]
    omega

/-! ## The columns of a run -/

/-- The context in which output column `X` is made, when the output left of `X` is `P`. -/
def ctxAt (M : Mountain) (cr x0 : Nat) (P : Mountain) (X : Nat) : Context :=
  ⟨M, P, X - (x0 - cr) * blockOf cr x0 X, blockOf cr x0 X, cr, x0 - cr, x0⟩

/-- The output agrees with `M` left of `x₀`, and each later column is made by `f` from the output
left of it. -/
def ColsFrom (f : Context → Result Column) (M : Mountain) (cr x0 : Nat) (R : Mountain) : Prop :=
  x0 ≤ R.size ∧ (∀ Y, Y < x0 → R[Y]? = M[Y]?) ∧
    ∀ X (hX : X < R.size), x0 ≤ X → f (ctxAt M cr x0 (R.extract 0 X) X) = .ok R[X]

theorem colsFrom_init {f : Context → Result Column} {M : Mountain} {cr x0 : Nat}
    (hx : x0 ≤ M.size) : ColsFrom f M cr x0 (M.extract 0 x0) := by
  refine ⟨by simp; omega, fun Y hY => ?_, fun X hX hX0 => ?_⟩
  · simp only [Array.getElem?_extract]
    split
    · simp
    · rename_i h; simp at h; omega
  · simp at hX; omega

theorem colsFrom_push {f : Context → Result Column} {M : Mountain} {cr x0 copies i x : Nat}
    {S : Mountain} {col : Column} (hcr : cr < x0) (hS : ColsFrom f M cr x0 S)
    (hx : x ∈ blockColumns cr x0 copies i) (hsize : S.size = x + (x0 - cr) * i)
    (hcol : f ⟨M, S, x, i, cr, x0 - cr, x0⟩ = .ok col) : ColsFrom f M cr x0 (S.push col) := by
  obtain ⟨hs0, hleft, hcols⟩ := hS
  refine ⟨by simp; omega, fun Y hY => ?_, fun X hX hX0 => ?_⟩
  · rw [← hleft Y hY, Array.getElem?_push_lt (by omega), Array.getElem?_eq_getElem (by omega)]
  · simp only [Array.size_push] at hX
    rcases Nat.lt_or_ge X S.size with hlt | hge
    · rw [extract_push_lt' S col hlt, Array.getElem_push_lt hlt]
      exact hcols X hlt hX0
    · have hXe : X = S.size := by omega
      subst hXe
      rw [extract_push_size', Array.getElem_push_eq]
      have hb : blockOf cr x0 S.size = i := by rw [hsize]; exact blockOf_spec hcr hx
      have hxe : S.size - (x0 - cr) * blockOf cr x0 S.size = x := by rw [hb]; omega
      unfold ctxAt
      rw [hxe, hb]
      exact hcol

/-- **The shape of a run.** -/
theorem expandDiagramO_cases {O : Oracles} {s : List Nat} {n : Nat} {R : Mountain}
    (h : expandDiagramO O s n = .ok R) :
    ∃ M, Canonical.build s = .ok M ∧
      ((s = [] ∧ R = M) ∨
       (s ≠ [] ∧ ∃ col t, M[M.size - 1]? = some col ∧ col.back? = some t ∧
         (((official t.row = 0 ∨ n = 0) ∧ R = M.pop) ∨
          (official t.row ≠ 0 ∧ n ≠ 0 ∧ ∃ root, t.left = some root ∧
            root.column < M.size - 1 ∧
            R.size = (M.size - 1) + ((List.range (n + 1)).map
              (fun i => (blockColumns root.column (M.size - 1) n i).length)).sum ∧
            ColsFrom (fun ctx => copyColumnO O ctx (official t.row)) M root.column
              (M.size - 1) R)))) := by
  unfold expandDiagramO at h
  obtain ⟨M, hM, h⟩ := bind_ok h
  refine ⟨M, mapError_ok (liftE_ok hM), ?_⟩
  split at h
  · rename_i hs
    left
    refine ⟨List.isEmpty_iff.mp hs, ?_⟩
    cases h
    rfl
  · rename_i hs
    right
    refine ⟨fun he => hs (by simp [he]), ?_⟩
    obtain ⟨col, hcol, h⟩ := bind_ok h
    obtain ⟨t, ht, h⟩ := bind_ok h
    have hcol' : M[M.size - 1]? = some col := by
      have := liftE_ok hcol
      unfold Expansion.columnAt at this
      split at this
      · cases this; assumption
      · cases this
    have ht' : col.back? = some t := by
      have := liftE_ok ht
      unfold Expansion.top at this
      split at this
      · cases this; assumption
      · cases this
    refine ⟨col, t, hcol', ht', ?_⟩
    dsimp only at h
    split at h
    · rename_i hτ
      left
      exact ⟨hτ, by cases h; rfl⟩
    · rename_i hτ
      right
      have hτ' : official t.row ≠ 0 := fun e => hτ (Or.inl e)
      have hn : n ≠ 0 := fun e => hτ (Or.inr e)
      obtain ⟨root, hroot, h⟩ := bind_ok h
      have hroot' : t.left = some root := by
        have := liftE_ok hroot
        unfold Expansion.leftOf at this
        split at this
        · cases this; assumption
        · cases this
      split at h
      · obtain ⟨_, h1, _⟩ := bind_ok h
        cases h1
      · rename_i hcr
        have hcr' : root.column < M.size - 1 := not_not.mp hcr
        obtain ⟨R1, hR1, h⟩ := bind_ok h
        cases h
        refine ⟨hτ', hn, root, hroot', hcr', ?_, ?_⟩
        · have hsum := forIn_sum Array.size
            (fun i => (blockColumns root.column (M.size - 1) n i).length) ?_ hR1
          · rw [hsum]
            simp only [Array.size_extract]
            omega
          · intro i _ S y hy
            obtain ⟨S', hS', hy⟩ := bind_ok hy
            cases hy
            refine ⟨S', rfl, ?_⟩
            have hin := forIn_sum Array.size (fun _ => 1) ?_ hS'
            · rw [hin]
              simp
            · intro x _ S0 y0 hy0
              split at hy0
              · obtain ⟨_, h1, _⟩ := bind_ok hy0
                cases h1
              · obtain ⟨c, _, hy0⟩ := bind_ok hy0
                cases hy0
                exact ⟨_, rfl, by simp⟩
        · refine forIn_invariant
            (ColsFrom (fun ctx => copyColumnO O ctx (official t.row)) M root.column (M.size - 1))
            ?_ (colsFrom_init (by omega)) hR1
          intro i _ S y hS hy
          obtain ⟨S', hS', hy⟩ := bind_ok hy
          cases hy
          refine ⟨S', rfl, ?_⟩
          refine forIn_invariant
            (ColsFrom (fun ctx => copyColumnO O ctx (official t.row)) M root.column (M.size - 1))
            ?_ hS hS'
          intro x hx S0 y0 hS0 hy0
          split at hy0
          · obtain ⟨_, h1, _⟩ := bind_ok hy0
            cases h1
          · rename_i hsz
            obtain ⟨c, hc, hy0⟩ := bind_ok hy0
            cases hy0
            exact ⟨_, rfl, colsFrom_push hcr' hS0 hx (not_not.mp hsz) hc⟩

end WyPto.Cmp
