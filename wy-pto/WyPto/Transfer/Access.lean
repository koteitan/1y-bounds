import WyPto.Transfer.Reading

/-! Recover the actual block containing a given column of a bump expansion,
and read the corresponding column in its preceding block. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

open OmegaY.Expansion.Dynamics (Expr next next_run)
variable {q w c : Nat}

theorem Stage.restrict (b : Stage t hl n) (hs : Same t.reduced A q)
    (ht : Same b.out B (q+b.shift)) (hq : q ≤ t.reduced.size) :
    b.action.Block A B t.root.column b.shift q :=
  b.block.change t.reduced_valid (t.physicalBlock_ready hl (n+1)).valid le_rfl hs ht hq

structure Run (t : Preparation f l) (D : Mountain) (q : Nat) where
  j : Nat
  n : Nat
  right : t.root.column < j
  upper : j ≤ f.length
  pos : 1 < l
  dest : j+(n+1)*(f.length-t.root.column) = q
  same : Same (t.physicalBlock pos (n+1)) D (q+1)

theorem find_run {e : Expr} (hv : e.val = f ++ [l]) (hl : 1 < l)
    (t : Preparation f l) (hm : 0 < m) (hq : f.length < q)
    (he : build (next e m).val = .ok D) (hc : D[q]? = some a) :
    Nonempty (Run t D q) := by
  obtain ⟨out, M, hD, hrun, _, hbuild, _⟩ := expand_total_canonical e.property m
  have ho : out = (next e m).val := Except.ok.inj (hrun.symm.trans (next_run e m))
  rw [ho, he] at hbuild
  rw [hv, t.expandDiagram_eq_spliceMountain hl hm] at hD
  have hE : D = t.spliceMountain hl m := (Except.ok.inj hbuild).trans (Except.ok.inj hD).symm
  subst D
  have hbound := (Array.getElem?_eq_some_iff.mp hc).1
  have hsize := hbound
  rw [t.spliceMountain_size, Splice.blockWidth] at hsize
  obtain ⟨b, j, hb, hj, hu, hd⟩ := locateBlock t.root_before_last hq hsize
  refine ⟨⟨j,b,hj,hu,hl,hd,?_⟩⟩
  intro i hi
  have hi' : i < (t.physicalBlock hl (b+1)).size := by
    rw [t.physicalBlock_size,Splice.blockWidth]
    omega
  exact (preserved_until t hl hb i hi').symm.trans
    (PreservesColumns.pop_prefix (t.physicalBlock hl m) i (by
      change i < (t.spliceMountain hl m).size
      omega))

namespace Run
variable (e : Run t D q)

abbrev width (_ : Run t D q) := f.length-t.root.column
abbrev offset (e : Run t D q) := (e.n+1)*e.width

theorem block :
    (stage t e.pos e.n).action.Block t.reduced D t.root.column e.offset (e.j+1) := by
  apply (stage t e.pos e.n).restrict (fun _ _ => rfl)
  · have he := e.dest
    unfold Stage.shift
    rw [show e.j+1+(e.n+1)*(f.length-t.root.column) = q+1 by omega]
    exact e.same
  · rw [t.reduced_size_eq]
    exact Nat.succ_le_succ e.upper

include e in
theorem base (hq : f.length < q) : Same t.reduced D (f.length+1) := by
  intro i hi
  exact ((stage t e.pos e.n).state.base_ambient i (by rw [t.reduced_size_eq]; omega)).symm.trans
    (e.same i (by omega))

theorem prev (hq : f.length < q) (h : Same D B (e.j+e.n*e.width+1)) :
    ∃ F : Map, F.Block t.reduced B t.root.column (e.n*e.width) (e.j+1) := by
  have hu := e.upper
  have hs : e.j+1 ≤ t.reduced.size := by rw [t.reduced_size_eq]; omega
  cases hn : e.n with
  | zero =>
    rw [hn,Nat.zero_mul,Nat.add_zero] at h
    rw [Nat.zero_mul]
    exact ⟨_,(Map.ident_block t.reduced_valid hs t.root.column).change
      t.reduced_valid t.reduced_valid hs (fun _ _ => rfl)
      (((e.base hq).small (by omega)).trans h) le_rfl⟩
  | succ k =>
    rw [hn] at h
    refine ⟨_,(stage t e.pos k).restrict (fun _ _ => rfl) ?_ hs⟩
    have he := e.dest
    rw [hn, Nat.succ_mul] at he
    change Same _ B (e.j+1+(k+1)*e.width)
    rw [show e.j+1+(k+1)*e.width = e.j+(k+1)*e.width+1 by omega]
    refine Same.trans ?_ h
    intro i hi
    unfold width at hi
    have hi' : i < (t.physicalBlock e.pos (k+1)).size := by
      rw [t.physicalBlock_size, Splice.blockWidth]
      omega
    exact (preserved_until t e.pos (show k+1 ≤ e.n+1 by omega) i hi').symm.trans
      (e.same i (by omega))

end Run

variable {f' g u : List Nat} {l' s₀ : Nat} {t' : Preparation f' l'} {P : Preparation g s₀}
    {hP : 1 < s₀}

theorem Stage.cut (o : Stage P hP 0) (hr : P.root.column = c) (hw : o.shift = w)
    (hs : Same P.reduced A q) (ht : Same o.out B (q+w)) (hq : q ≤ P.reduced.size) :
    o.action.Block A B c w q := by
  subst c w
  exact o.restrict hs ht hq

theorem two_routes (o : Stage P hP 0) (hr : P.root.column = c) (hw : o.shift = w)
    (hd : build v = .ok D) (hc : build u = .ok C)
    (source : Same P.reduced D q) (target : Same o.out C (q+w))
    (hsize : q ≤ P.reduced.size) (hq : q ≤ c+w) (hcy : c < f.length)
    (hf : f'.length = f.length+w) (hy : f.length < q)
    (e : Run t D q) (e' : Run t' C (q+w))
    (roots : (c ≤ t.root.column ∧ t'.root.column = t.root.column+w) ∨
      (t.root.column ≤ c ∧ t'.root.column = t.root.column)) :
    edges (col C (q+w)) = (edges (col D q)).flatMap (o.action.send C) := by
  have h := e.block
  have k := o.cut hr hw source target hsize
  have g' := e'.block
  have h1 := e.right
  have h2 := e.upper
  have h3 : e.j + e.offset = q := e.dest
  have h4 := e'.right
  have h5 := e'.upper
  have h6 : e'.j + e'.offset = q+w := e'.dest
  have hj : e.j < t.reduced.size := by rw [t.reduced_size_eq]; omega
  have base := e'.base (by omega)
  rw [← h3] at k ⊢
  rcases roots with ⟨left,move⟩ | ⟨left,fix⟩
  · have eq : e.offset = e'.offset := by
      apply align_shifts (s := e.offset) (s' := e'.offset) (j' := e'.j - w) h1 h2 (by omega) (by omega) (by omega)
        ⟨e.n+1,by omega,rfl⟩
      exact ⟨e'.n+1,by omega,congrArg ((e'.n+1) * ·)
        (show f'.length-t'.root.column = f.length-t.root.column by omega)⟩
    have je : e'.j = e.j+w := by omega
    rw [move,← eq,je] at g'
    have leg := o.cut hr hw
      ((source.small (show e.j+1 ≤ q by omega)).trans ((e.base hy).symm.small (by omega)))
      ((target.small (by omega)).trans (base.symm.small (by omega))) (by omega)
    exact Map.shifted t.reduced_valid hd hc hj left h1 leg g' h k (base.small (by omega))
  · have one : e'.n+1 = 1 := by
      by_contra hn
      have hmul := Nat.mul_le_mul_right e'.width (show 2 ≤ e'.n+1 by omega)
      change 2*e'.width ≤ e'.offset at hmul
      rw [Nat.two_mul,Run.width] at hmul
      omega
    have dy : e'.offset = f'.length-t'.root.column := by
      unfold Run.offset
      rw [one,Nat.one_mul]
    have dx : e.offset = e.n*e.width + (f.length-t.root.column) := Nat.succ_mul _ _
    have je : e'.j = e.j+e.n*e.width := by omega
    have stable : Same P.reduced o.out q :=
      fun i hi => (o.state.base_ambient i (hi.trans_le hsize)).symm
    have common := source.symm.trans (stable.trans (target.small (by omega)))
    obtain ⟨F,leg⟩ := e.prev hy ((common.small (by omega)).trans (base.symm.small (by omega)))
    rw [fix,je] at g'
    exact Map.fixed t.reduced_valid t'.reduced_build hd hc hj left h1
      (by omega) leg g' h k (by omega)
end
end WyPto.Chain.Subdivision
