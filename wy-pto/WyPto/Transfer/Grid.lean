import WyPto.Transfer.Restriction

/-! The two block configurations. At and to the left of the inner
root an intervening copy respects the literal boundary occurrences.
Strictly to its right the edge substitution commutes by induction. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}

open WyPto.Cmp

namespace Map

variable {F G H K : Map} {r c w d k L m q x y : Nat} {u z : List Nat}

theorem Block.cancel (f : F.Block A B r d L) (g : G.Region B C c m)
    (hb : build u = .ok B) (hc : build z = .ok C) (hp : p ≤ r) (h : p < L)
    (hk : F.dest p < m) (hi : i < (col A p).size) :
    (G.comp F).image C p i = G.image C p i := by
  rcases hp.eq_or_lt with rfl|lt
  · have le := hk
    rw [f.dest le_rfl] at le
    exact (f.anchor h).transfer g hb hc (by omega) hk hi
  simp [comp,image,f.before lt,f.initial _ lt]

theorem square_rows (hc : MountainValid C) (l : Side F G A B C p) (r : Side H K A D C p)
    (hd : (G.comp F).dest p = (K.comp H).dest p)
    (he : ∀ i, i < (col A p).size → (G.comp F).image C p i = (K.comp H).image C p i) :
    Square F G H K A B C D p := by
  refine ⟨l,r,hd,fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|lt
  · rw [l.end_eq,r.end_eq,hd]
  have a := he i lt
  unfold image at a
  rw [hd] at a
  have hb := l.second.bound (l.first.bound lt)
  rw [show G.dest (F.dest p) = K.dest (H.dest p) from hd] at hb
  exact row_inj hc hb (r.second.bound (r.first.bound lt)) a

theorem finish (ha : MountainValid A) (hj : 0 < j) (hs : j < A.size)
    (h : ∀ p, p < j → Square F G H K A B C D p)
    (hf : F.Copy A B j) (hg : G.Copy B C (F.dest j))
    (hh : H.Copy A D j) (he : G.dest (F.dest j) = q) (he' : H.dest j = x) :
    edges (col C q) = (edges (col D x)).flatMap (K.send C) := by
  rw [← he,← he',hg.output,hf.output,hh.output]
  exact commute ha hj hs h (fun _ => id)

theorem shifted (ha : MountainValid A) (hd : build v = .ok D) (hc : build u = .ok C)
    (hs : j < A.size) (hr : c ≤ r) (hj : r < j)
    (f : F.Block A B c w (j+1)) (g : G.Block B C (r+w) d (j+w+1))
    (h : H.Block A D r d (j+1)) (k : F.Block D C c w (j+d))
    (old : Same B C (j+w)) :
    edges (col C (j+d+w)) = (edges (col D (j+d))).flatMap (F.send C) := by
  have hf := f.dest (hr.trans hj.le)
  have hh := h.dest hj.le
  have hg : G.dest (F.dest j) = j+d+w := by rw [hf,g.dest (by omega)]; omega
  refine finish ha (by omega) hs ?_ (f.copies j (by omega) (by omega))
    (g.copies _ (by omega) (by omega)) (h.copies j hj (by omega)) hg hh
  intro p hp
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have fe : F.dest p < j+w := by rw [f.shift,shiftParent]; split <;> omega
    have he : H.dest p < j+d := by rw [h.shift,shiftParent]; split <;> omega
    have eq : (G.comp F).dest p = (F.comp H).dest p := by
      simp only [comp,Function.comp_apply,h.shift,f.shift,g.shift,shiftParent]
      split_ifs <;> omega
    rcases le_or_gt p r with le|gt
    · refine square_rows (build_valid_of_success hc)
        ⟨f.shape _ (by omega),g.shape _ (by omega)⟩
        ⟨h.shape _ (by omega),k.shape _ he⟩ eq ?_
      intro i hi
      have lb : F.dest p ≤ r+w := by rw [f.shift,shiftParent]; split <;> omega
      rw [h.cancel k.toRegion hd hc le (by omega) he hi]
      change G.image C (F.dest p) (F.pos p i) = _
      rw [g.literal _ lb (by omega) _ ((f.shape _ (by omega)).bound hi)]
      simp only [image,row,old.at_col fe]
    · have fp := f.dest (hr.trans gt.le)
      have hp' := h.dest gt.le
      exact square_of_copy ha (by omega) (by omega) (fun x hx => ih _ hx (by omega))
        (f.copies p (by omega) (by omega)) (g.copies _ (by omega) (by omega))
        (h.copies _ gt (by omega)) (k.copies _ (by omega) he) eq

theorem fixed (ha : MountainValid A) (hb : build z = .ok B) (hd : build v = .ok D)
    (hc : build u = .ok C) (hs : j < A.size) (hr : r ≤ c) (hj : r < j)
    (hcross : c < r+d)
    (f : F.Block A B r x (j+1)) (g : G.Block B C r y (j+x+1))
    (h : H.Block A D r d (j+1)) (k : K.Block D C c w (j+d))
    (width : x+y = d+w) :
    edges (col C (j+d+w)) = (edges (col D (j+d))).flatMap (K.send C) := by
  have hf := f.dest hj.le
  have hh := h.dest hj.le
  have hg : G.dest (F.dest j) = j+d+w := by rw [hf,g.dest (by omega)]; omega
  refine finish ha (by omega) hs ?_ (f.copies j hj (by omega))
    (g.copies _ (by omega) (by omega)) (h.copies j hj (by omega)) hg hh
  intro p hp
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have fe : F.dest p < j+x+1 := by rw [f.shift,shiftParent]; split <;> omega
    have he : H.dest p < j+d := by rw [h.shift,shiftParent]; split <;> omega
    have eq : (G.comp F).dest p = (K.comp H).dest p := by
      simp only [comp,Function.comp_apply,h.shift,f.shift,g.shift,k.shift,shiftParent]
      split_ifs <;> omega
    rcases le_or_gt p r with le|gt
    · refine square_rows (build_valid_of_success hc)
        ⟨f.shape _ (by omega),g.shape _ fe⟩
        ⟨h.shape _ (by omega),k.shape _ he⟩ eq ?_
      intro i hi
      have l : col A p = col B p := le.eq_or_lt.elim
        (fun e => by subst p; exact (f.anchor (by omega)).base) (fun lt => f.old p lt (by omega))
      have m : col A p = col D p := le.eq_or_lt.elim
        (fun e => by subst p; exact (h.anchor (by omega)).base) (fun lt => h.old p lt (by omega))
      rw [f.cancel g.toRegion hb hc le (by omega) fe hi,h.cancel k.toRegion hd hc le (by omega) he hi,
        g.literal _ le (by omega) _ (l ▸ hi),k.literal _ (le.trans hr) (by omega) _ (m ▸ hi)]
      simp only [row,← l,← m]
    · have fp := f.dest gt.le
      have hp' := h.dest gt.le
      exact square_of_copy ha (by omega) (by omega) (fun a lt => ih _ lt (by omega))
        (f.copies p gt (by omega)) (g.copies _ (by omega) fe)
        (h.copies _ gt (by omega)) (k.copies _ (by omega) he) eq

end Map
end
end WyPto.Chain.Subdivision
