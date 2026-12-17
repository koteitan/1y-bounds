import WyPto.Total.WTop
import OmegaY.Canonical.ShapeLocality
import OmegaY.Canonical.DecrementBuild
import OmegaY.Canonical.Domain
import OmegaY.Canonical.BuildSplit
import OmegaY.Geometry.FatherUpperBound

/-!
# `HypWTop` from the equality pattern in `D₁` (06-k1 Lemma 4.1)

Let `before = M(front ++ [last])` and `after = M(front ++ [last - 1])`. The last column of
`before` is grown from the same cells as that of `after` (rows and stored left endpoints), with
values larger by one, until the first node `u` whose parent search at threshold `v(u) + 1` meets
a node of value `v(u)`; the top sits right above `u`, its father is that node `q` and its row is
`B(row u, row q)`. The searches read only the current cell's row and left endpoint and the
columns left of it (`findParentAux_eq_of_same_shape`), so they can be run in `after`.

For `W(s)`, `after = D₁`, so 06-k1 Lemma 5.1 (`HypWTop`) reduces to a statement about `D₁`
only (`HypEqD1`): along column `L` of `D₁`, below the highest node `u_k` under `τ`, no search at
threshold `v + 1` meets value `v`, and at `u_k` it meets `q` (the highest node of column `x₀`
under `τ`) with `B(row u_k, row q) = τ`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

theorem cellAt_frame_node (M : Mountain) (u : (Frame.ofMountain M).Node) :
    cellAt M (Frame.ref u) = .ok ((Frame.ofMountain M).cell u) := by
  obtain ⟨⟨c, hc⟩, ⟨i, hi⟩⟩ := u
  have hc' : c < M.size := hc
  have hi' : i < (M[c]'hc').size := hi
  simp [cellAt, Frame.ref, Frame.cell, Frame.ofMountain, Array.getElem?_eq_getElem hc',
    Array.getElem?_eq_getElem hi']

/-- The equality pattern of the searches at threshold `v + 1` along a column `L` of `D`. -/
def EqPattern (D : Mountain) (L : Nat) (nodes : Column) (k : Nat) (q : Ref) (qc : Cell)
    (τ : Row) : Prop :=
  (∀ (i : Nat) (c : Cell), 1 ≤ i → i < k → nodes[i]? = some c → ∀ (r : Ref) (rc : Cell),
    findParentAux D (c.value + 1) L ⟨L, i⟩ = .ok r → cellAt D r = .ok rc → rc.value ≠ c.value) ∧
  ∃ c, nodes[k]? = some c ∧ findParentAux D (c.value + 1) L ⟨L, k⟩ = .ok q ∧
    cellAt D q = .ok qc ∧ qc.value = c.value ∧ Row.B c.row qc.row = τ

theorem getElem_of_eq_col {A B : Column} (h : A = B) {i : Nat} (hA : i < A.size)
    (hB : i < B.size) : A[i] = B[i] := by
  subst h; rfl

/-- **06-k1 Lemma 4.1 at a known equality pattern.** -/
theorem top_of_eqPattern {front : List Nat} {last : Nat} {before after : Mountain}
    (hBu : build (front ++ [last]) = .ok before) (hAu : build (front ++ [last - 1]) = .ok after)
    (hl : 1 < last) {nodes : Column} (hN : after[front.length]? = some nodes) {k : Nat}
    (hk : 1 ≤ k) {q : Ref} {qc : Cell} {τ : Row}
    (hE : EqPattern after front.length nodes k q qc τ) :
    ∃ (old : Column) (top : Cell), before[front.length]? = some old ∧ old.back? = some top ∧
      top.row = τ ∧ top.left = some q := by
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, _, _⟩ :=
    build_decrement_columns hBu hAu hl
  have hF := build_normal_of_success hBu
  have hold : before[front.length]? = some oldColumn := by rw [hb]; simp [← hsize]
  have hnew : after[front.length]? = some newColumn := by rw [ha]; simp [← hsize]
  rw [hnew] at hN
  obtain rfl := Option.some.inj hN
  have hcols : ∀ c, c < front.length → before[c]? = after[c]? := by
    intro c hc
    rw [hb, ha]
    have hc' : c < left.size := by omega
    simp [Array.getElem?_push, Nat.ne_of_lt hc']
  have hLt : front.length < before.size := (Array.getElem?_eq_some_iff.mp hold).1
  have hget : before[front.length]'hLt = oldColumn := (Array.getElem?_eq_some_iff.mp hold).2
  -- the nodes of the last column of `before`
  let node : (i : Nat) → i < oldColumn.size → (Frame.ofMountain before).Node :=
    fun i hi => ⟨⟨front.length, hLt⟩,
      ⟨i, by show i < (before[front.length]'hLt).size; rw [hget]; exact hi⟩⟩
  have hcell : ∀ i (hi : i < oldColumn.size),
      (Frame.ofMountain before).cell (node i hi) = oldColumn[i] := by
    intro i hi
    exact getElem_of_eq_col hget _ hi
  have hupper : ∀ i (hi : i + 1 < oldColumn.size),
      (Frame.ofMountain before).upper (node i (by omega)) = some (node (i + 1) hi) := by
    intro i hi
    have h' : i + 1 < (Frame.ofMountain before).length ⟨front.length, hLt⟩ := by
      show i + 1 < (before[front.length]'hLt).size; rw [hget]; exact hi
    simp only [Frame.upper, node]
    rw [dif_pos h']
  have hnoupper : ∀ i (hi : i < oldColumn.size), i + 1 = oldColumn.size →
      (Frame.ofMountain before).upper (node i hi) = none := by
    intro i hi he
    have h' : ¬ i + 1 < (Frame.ofMountain before).length ⟨front.length, hLt⟩ := by
      show ¬ i + 1 < (before[front.length]'hLt).size; rw [hget]; omega
    simp only [Frame.upper, node]
    rw [dif_neg h']
  -- the decremented column
  have hdec : ∀ i (hi : i + 1 < oldColumn.size), newColumn[i]? = some (decCell oldColumn[i]) := by
    intro i hi
    rw [← Array.getElem?_toList, hlist, decrementPrefix_append_getElem?
      (by simp only [Array.length_toList]; omega), Array.getElem?_toList]
    simp [Array.getElem?_eq_getElem (by omega : i < oldColumn.size)]
  -- one growth step of the last column of `before`, run in `after`
  have step : ∀ i (h1 : 1 ≤ i) (hi : i + 1 < oldColumn.size),
      ∃ p : (Frame.ofMountain before).Node,
        findParentAux after ((decCell oldColumn[i]).value + 1) front.length
            ⟨front.length, i⟩ = .ok (Frame.ref p) ∧
        cellAt after (Frame.ref p) = .ok ((Frame.ofMountain before).cell p) ∧
        oldColumn[i + 1].value = oldColumn[i].value - ((Frame.ofMountain before).cell p).value ∧
        oldColumn[i + 1].row = Row.B oldColumn[i].row ((Frame.ofMountain before).cell p).row ∧
        oldColumn[i + 1].left = some (Frame.ref p) ∧
        ((Frame.ofMountain before).cell p).value < oldColumn[i].value ∧
        1 < oldColumn[i].value := by
    intro i h1 hi
    have hreal : Frame.Real (node i (by omega)) := by show 0 < i; omega
    obtain ⟨p, hP, hrow, hval, hleft⟩ := hF.upper_step _ _ hreal (hupper i hi)
    have hgt := hF.upper_nontrivial _ _ hreal (hupper i hi)
    have hPv := Frame.P_value hF.toOrdered hP
    have hPc := Frame.P_column_lt hF.toOrdered hP
    have hfind := (Executable.findParent_ref_iff hF.toOrdered _ p).mpr hP
    have hcellB : cellAt before ⟨front.length, i⟩ = .ok oldColumn[i] := by
      have h := cellAt_frame_node before (node i (by omega))
      rw [hcell] at h
      exact h
    have hcellA : cellAt after ⟨front.length, i⟩ = .ok (decCell oldColumn[i]) := by
      simp [cellAt, hnew, hdec i hi]
    change findParent before ⟨front.length, i⟩ = .ok (Frame.ref p) at hfind
    simp only [findParent, hcellB, except_bind_ok] at hfind
    have hshape := findParentAux_eq_of_same_shape hcellB hcellA (by simp) (by simp)
      (fun c hc => hcols c hc) oldColumn[i].value front.length
    simp only [Frame.value, Frame.height, hcell] at hval hrow hleft hgt hPv
    refine ⟨p, ?_, ?_, hval, hrow, hleft, hPv.2, hgt⟩
    · have he : (decCell oldColumn[i]).value + 1 = oldColumn[i].value := by
        simp only [decCell_value]; omega
      rw [he, ← hshape]; exact hfind
    · rw [cellAt_eq_of_column_eq (ref := Frame.ref p) (hcols p.1.val hPc).symm]
      exact cellAt_frame_node before p
  -- the column has at least three cells
  have hn2 : 2 ≤ oldColumn.size := by
    have h := hF.toOrdered.length_ge_two ⟨front.length, hLt⟩
    change 2 ≤ (before[front.length]'hLt).size at h
    rw [hget] at h
    exact h
  have htopv : ∀ i (hi : i < oldColumn.size), 1 ≤ i → i + 1 = oldColumn.size →
      oldColumn[i].value ≤ 1 := by
    intro i hi h1 he
    by_contra hn
    have hreal : Frame.Real (node i hi) := by show 0 < i; omega
    have hv : 1 < (Frame.ofMountain before).value (node i hi) := by
      simp only [Frame.value, hcell]; omega
    obtain ⟨v, hv'⟩ := hF.upper_exists _ hreal hv
    rw [hnoupper i hi he] at hv'
    cases hv'
  have hn3 : 3 ≤ oldColumn.size := by
    obtain ⟨u, hRef, _, _, _, hValue⟩ := build_last_bottom_node hBu
    have hu : u = node 1 (by omega) :=
      Executable.ref_injective _ (by rw [hRef]; rfl)
    rw [hu] at hValue
    simp only [Frame.value, hcell] at hValue
    by_contra hn
    have := htopv 1 (by omega) (le_refl _) (by omega)
    omega
  obtain ⟨hE1, c, hck, hfq, hqc, hqv, hB⟩ := hE
  -- the top is right above `u_k`
  have hkn : k + 2 = oldColumn.size := by
    rcases Nat.lt_trichotomy (k + 2) oldColumn.size with hlt | heq | hgt
    · exfalso
      obtain ⟨p, hfp, hcp, hval, _, _, hlt', hgt1⟩ := step k hk (by omega)
      have hceq : c = decCell oldColumn[k] :=
        Option.some.inj (hck.symm.trans (hdec k (by omega)))
      rw [hceq] at hfq hqv
      rw [hfq] at hfp
      obtain rfl := Except.ok.inj hfp
      rw [hqc] at hcp
      obtain rfl := Except.ok.inj hcp
      simp only [decCell_value] at hqv
      obtain ⟨_, _, _, _, _, _, hgt2⟩ := step (k + 1) (by omega) (by omega)
      omega
    · exact heq
    · exfalso
      obtain ⟨p, hfp, hcp, hval, _, _, hlt', hgt1⟩ :=
        step (oldColumn.size - 2) (by omega) (by omega)
      have h1 := htopv (oldColumn.size - 2 + 1) (by omega) (by omega) (by omega)
      have hne := hE1 (oldColumn.size - 2) _ (by omega) (by omega)
        (hdec (oldColumn.size - 2) (by omega)) _ _ hfp hcp
      simp only [decCell_value] at hne
      omega
  obtain ⟨p, hfp, hcp, _, hrow, hleft, _, _⟩ := step k hk (by omega)
  have hceq : c = decCell oldColumn[k] :=
    Option.some.inj (hck.symm.trans (hdec k (by omega)))
  rw [hceq] at hfq hqv hB
  rw [hfq] at hfp
  obtain rfl := Except.ok.inj hfp
  rw [hqc] at hcp
  obtain rfl := Except.ok.inj hcp
  refine ⟨oldColumn, oldColumn[k + 1], hold, ?_, ?_, hleft⟩
  · rw [Array.back?_eq_getElem?, show oldColumn.size - 1 = k + 1 by omega]
    exact Array.getElem?_eq_getElem (by omega)
  · rw [hrow, ← hB]
    simp

/-- The equality pattern of 06-k1 Lemma 4.1 for `W(s)`, stated in `D₁` only. -/
def HypEqD1 : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l),
    ∃ (nodes : Column) (k iq : Nat) (qc : Cell),
      (p.physicalBlock hl 1)[f.length + (f.length - p.root.column)]? = some nodes ∧ 1 ≤ k ∧
      EqPattern (p.physicalBlock hl 1) (f.length + (f.length - p.root.column)) nodes k
        ⟨f.length, iq⟩ qc p.lastTop.row ∧
      ∀ (nodesX : Column) (i : Nat) (c : Cell), p.reduced[p.reduced.size - 1]? = some nodesX →
        nodesX[i]? = some c → c.row < p.lastTop.row → c.row ≤ qc.row

theorem hypWTop_of_eq (h : HypEqD1) : HypWTop := by
  intro s f l hs hl p f' l' hW p'
  have hroot := p.root_before_last
  have hlen2 := next_two_length s hs hl p
  have hL : 1 ≤ f.length + (f.length - p.root.column) ∧
      f.length + (f.length - p.root.column) <
        (OmegaY.Expansion.Dynamics.next s 2).val.length := by
    constructor <;> omega
  have hf' : f'.length = f.length + (f.length - p.root.column) := by
    have h1 := stepW_len hL
    rw [hW] at h1
    simp at h1
    omega
  have hl' : 1 < l' := by
    obtain ⟨f2, l2, h2, hl2⟩ := stepW_last hL
    rw [hW] at h2
    have h3 := (List.append_inj' h2 rfl).2
    simp only [List.cons.injEq, and_true] at h3
    omega
  have hred := stepW_reduced_eq_block_one s hs hl p hW p'
  obtain ⟨nodes, k, iq, qc, hN, hk, hE, hmax⟩ := h s f l hs hl p
  have hA : build (f' ++ [l' - 1]) = .ok (p.physicalBlock hl 1) := by
    rw [← hred]; exact p'.reduced_build
  have hN' : (p.physicalBlock hl 1)[f'.length]? = some nodes := by rw [hf']; exact hN
  have hE' : EqPattern (p.physicalBlock hl 1) f'.length nodes k ⟨f.length, iq⟩ qc
      p.lastTop.row := by
    rw [hf']; exact hE
  obtain ⟨old, top, hold, hback, hrow, hleft⟩ :=
    top_of_eqPattern p'.initial_build hA hl' hN' hk hE'
  have htopeq : p'.lastTop = top := by
    have h1 := p'.initial_top
    rw [hold] at h1
    simp only [Option.bind_some] at h1
    exact Option.some.inj (h1.symm.trans hback)
  have hrooteq : p'.root = ⟨f.length, iq⟩ := by
    have h1 := p'.top_left
    rw [htopeq, hleft] at h1
    exact (Option.some.inj h1).symm
  have hrc : p'.rootCell = qc := by
    have h1 := p'.restored_root
    rw [hred, hrooteq] at h1
    obtain ⟨_, _, _, hqc, _, _⟩ := hE'.2
    exact Except.ok.inj (h1.symm.trans hqc)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrooteq, p.reduced_size_eq]; simp
  · rw [htopeq, hrow]
  · intro nodesX i c hX hc hcτ
    rw [hrc]
    exact hmax nodesX i c hX hc hcτ

/-- **|official ω-Y| = |weak ω-Y|** from (6.6), the equality pattern in `D₁` and (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_eq_TR (h66 : Hyp66pos) (hE : HypEqD1) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_wtop_TR h66 (hypWTop_of_eq hE) htr

end WyPto.Chain

#print axioms WyPto.Chain.top_of_eqPattern
#print axioms WyPto.Chain.hypWTop_of_eq
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_eq_TR
