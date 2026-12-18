import WyPto.Transfer.Link

/-!
# The remaining comparison for the two bumped expansions

The first parent identity is unconditional for every adjacent pair of
frames. Only the second identity needs a hypothesis at the first difference.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp WyPto.Mountain
open OmegaY.Expansion.Dynamics (Expr Lex next)

/-- The data for adjacent frames, including the actual reference map. -/
structure LinkedFrames (cr w : Nat) (a u : Expr) where
  f : List Nat
  l : Nat
  f' : List Nat
  l' : Nat
  ha : a.val = f ++ [l]
  hu : u.val = f' ++ [l']
  hl : 1 < l
  p : Preparation f l
  p' : Preparation f' l'
  link : WLink p hl p'
  root : p.root.column = cr
  width : f.length - p.root.column = w
  refs : List Ref
  map : BlockRefs p refs

theorem linkedFrames_of_seq {z : Expr} {front : List Nat} {last : Nat}
    (hz : z.val = front ++ [last]) (hlast : 1 < last)
    (p0 : Preparation front last) (k : Nat) :
    let w := front.length - p0.root.column
    Nonempty (LinkedFrames (front.length + k*w - w) w
      (Wseq z front.length w k) (Wseq z front.length w (k+1))) := by
  intro w
  obtain ⟨f, l, ha, hl, hf, hroot⟩ := shape_of_gen hypSSgen_holds z hz hlast p0 rfl k
  obtain ⟨f', l', hu, hl', _⟩ := shape_of_gen hypSSgen_holds z hz hlast p0 rfl (k+1)
  obtain ⟨p⟩ := exists_preparation ha hl
  obtain ⟨p'⟩ := exists_preparation hu hl'
  obtain ⟨refs, hm⟩ := blockRefs_exist p hl
  have hr : p.root.column + w = f.length := hroot p
  have hw : f.length - p.root.column = w := by omega
  refine ⟨⟨f, l, f', l', ha, hu, hl, p, p', ?_, by change f.length = front.length + k*w at hf; omega,
    hw, refs, hm⟩⟩
  apply hypWLink_holds _ _ _ ha hl p _ _
  rw [hw, hf, Nat.add_assoc, ← Nat.succ_mul]
  exact hu

variable {cr w y : Nat} {a u : Expr}

theorem LinkedFrames.parents_eq (b : LinkedFrames cr w a u) {q : Nat}
    (hlo : cr < q) (hhi : q < a.val.length) {A U : Mountain} {ca cu : Column}
    (ha : build a.val = .ok A) (hu : build u.val = .ok U)
    (hca : A[q]? = some ca) (hcu : U[q+w]? = some cu) :
    parents cu = copiedParents A U b.p.root w q b.refs ca := by
  rw [b.ha, b.p.initial_build] at ha
  rw [b.hu, b.p'.initial_build] at hu
  obtain rfl := Except.ok.inj ha
  obtain rfl := Except.ok.inj hu
  rw [b.ha, List.length_append, List.length_singleton] at hhi
  have hcu' : b.p'.initial[q + (b.f.length - b.p.root.column)]? = some cu := by
    rw [b.width]; exact hcu
  simpa only [b.width] using
    link_parents b.link b.map (by rwa [b.root]) (by omega) hca hcu'

/-- Only the column of the two expansions at their first possible
disagreement with the frames. -/
def ExpandedParents (b : LinkedFrames cr w a u) (y : Nat) : Prop :=
  ∀ (hy : 1 ≤ y) (ha : y < a.val.length) (hu : y+w < u.val.length),
    let m := a.val.length - y
    let e := next (bumpAt a y hy ha) m
    let e' := next (bumpAt u (y+w) (by omega) hu) m
    ¬ Lex e a → ¬ (u.val <+: e'.val) →
    ∀ q, y < q → q < a.val.length →
      a.val.take q = e.val.take q → u.val.take (q+w) = e'.val.take (q+w) →
      (a.val[q]? ≠ e.val[q]? ∨ u.val[q+w]? ≠ e'.val[q+w]?) →
      ∀ E E' : Mountain, build e.val = .ok E → build e'.val = .ok E' →
      ∀ ce ce', E[q]? = some ce → E'[q+w]? = some ce' →
        parents ce' = copiedParents E b.p'.initial b.p.root w q b.refs ce

theorem ExpandedParents.frame {b : LinkedFrames cr w a u}
    (h : ExpandedParents b y) (hcy : cr < y) : FrameParents cr w y a u := by
  intro hy ha hu m e e' hle hnp
  apply copyAtDifference_of_gaps
  intro q hyq hq hs ht hd A E U E' hA hE hU hE' ca ce cu ce' hca hce hcu hce'
  refine ⟨b.p.root, b.refs, b.root, b.parents_eq (hcy.trans hyq) hq hA hU hca hcu, ?_⟩
  rw [b.hu, b.p'.initial_build] at hU
  rw [← Except.ok.inj hU]
  exact h hy ha hu hle hnp q hyq hq hs ht hd E E' hE hE' ce ce' hce hce'

def HypExpandedParents : Prop :=
  ∀ (z : Expr), Dynamics.Generated z → WyPto.Dyn.Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p : Preparation front last),
      let w := front.length - p.root.column
      ∀ k y, front.length + k*w < y+w → y < front.length + k*w →
        ∀ b : LinkedFrames (front.length + k*w - w) w
          (Wseq z front.length w k) (Wseq z front.length w (k+1)), ExpandedParents b y

theorem hypFrameParents_of_expanded (h : HypExpandedParents) : HypFrameParents := by
  intro z hzg hzo hzu f l hz hl p w k y hlo hhi
  obtain ⟨b⟩ := linkedFrames_of_seq hz hl p k
  have := p.root_before_last
  exact (h z hzg hzo hzu f l hz hl p k y hlo hhi b).frame (by dsimp [w] at *; omega)

theorem hypTRw_of_expanded (h : HypExpandedParents) : HypTRw :=
  hypTRw_of_parents (hypFrameParents_of_expanded h)

theorem official_of_weak_of_cells_expanded (hc : HypRmkCells) (hp : HypExpandedParents)
    {u : Expr} (hu : Dynamics.Generated u) : WyPto.Dyn.Generated u :=
  official_of_weak_of_cells_parents hc (hypFrameParents_of_expanded hp) hu

theorem omegaType_eq_weak_of_cells_expanded (hc : HypRmkCells) (hp : HypExpandedParents) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_parents hc (hypFrameParents_of_expanded hp)

end WyPto.Chain

#print axioms WyPto.Chain.LinkedFrames.parents_eq
#print axioms WyPto.Chain.hypTRw_of_expanded
#print axioms WyPto.Chain.official_of_weak_of_cells_expanded
#print axioms WyPto.Chain.omegaType_eq_weak_of_cells_expanded
