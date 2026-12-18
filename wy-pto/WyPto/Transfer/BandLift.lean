import WyPto.Transfer.LastMarker
import WyPto.Mountain.YNode
import WyPto.Mountain.RowsAux

/-!
# Above a marker target the next maximum is a lift of the old maximum
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Expansion
open WyPto.Mountain (RowIn CandRow rowIn_iff marker_root_row marker_current_eq)

variable {f : List Nat} {l i shift rc X e : Nat} {p : Preparation f l}
  {A D : Mountain} {refs : List Ref} {C K B U z : Row} {m : Ref} {x : Cell}

def NoBoundary (p : Preparation f l) (C B : Row) : Prop :=
  ∀ b ∈ p.boundaries, C < b → B ≤ b

private theorem cut_index {a : Column} (hV : ColumnValid A i a) (B : Row) :
    ∃ k : Nat, ∀ (j : Nat) (u : Cell), a[j]? = some u → (j < k ↔ u.row < B) := by
  classical
  have h : ∃ k : Nat, ∀ (j : Nat) (u : Cell), a[j]? = some u → k ≤ j → B ≤ u.row := by
    refine ⟨a.size,?_⟩
    intro j u hj hle
    exact absurd (Array.getElem?_eq_some_iff.mp hj).1 (not_lt.mpr hle)
  refine ⟨Nat.find h,?_⟩
  intro j u hj
  constructor
  · intro hlt
    by_contra! hge
    apply not_le.mpr hlt (Nat.find_min' h ?_)
    intro k v hk hle
    rcases hle.eq_or_lt with rfl | lt
    · cases Option.some.inj (hj.symm.trans hk); exact hge
    exact hge.trans (hV.rows_strict _ _ _ _ hj hk lt).le
  · exact fun hu => lt_of_not_ge (fun hle => not_lt.mpr (Nat.find_spec h _ _ hj hle) hu)

theorem marker_boundary (hl : 1 < l) (hm : BucketMem p.marked i m)
    (hx : CellAt p.reduced m x) (hp : 0 < x.row) : x.row ∈ p.boundaries := by
  obtain ⟨j,a,y,hj,ha,hy,he,_⟩ := marker_root_row p hl hm hx
  rw [← he]
  exact p.root_prefix_mem_boundaries
    ((WyPto.Mountain.initial_eq_reduced_of_lt p hl p.root_before_last).trans ha) hy hj
    (ne_of_gt (hp.trans_eq he.symm))

theorem band_lift (hl : 1 < l)
    (d : ColumnCopyData A p.marked refs i shift rc)
    (hd : p.reduced[i]? = some d.sources) (hn : NoPrematureOne d.sources)
    (hm : BucketMem p.marked i m) (hx : CellAt p.reduced m x)
    (hC : x.row = C) (hk : referenceAt A refs C = .ok K)
    (hg : NoBoundary p C B) (hlo : K < z) (hhi : z < B) :
    CandRow d z ↔ ∃ u, RowIn p.reduced i u ∧ C < u ∧ u < B ∧ z = Row.lift C K u := by
  have he := (congrArg Cell.row (marker_current_eq d hd hm hx)).trans hC
  have ht := (d.marker_data m hm).reference
  rw [he] at ht
  have he' := Except.ok.inj (ht.symm.trans hk)
  obtain ⟨k,hk'⟩ := cut_index d.source_valid B
  have hnext : ∀ n ∈ d.bucket, n.index ≤ m.index ∨ k ≤ n.index := by
    intro n hn
    rcases le_or_gt n.index m.index with h | h
    · exact .inl h
    have hlt := d.source_valid.rows_strict _ _ _ _ (d.marker_data m hm).current_at
      (d.marker_data n hn).current_at h
    rw [he] at hlt
    have hc : CellAt p.reduced n (d.marker_data n hn).current :=
      ⟨_,by rw [d.marker_columns n hn]; exact hd,(d.marker_data n hn).current_at⟩
    have hB := hg _ (marker_boundary hl hn hc ((Row.zero_le _).trans_lt hlt)) hlt
    exact .inr (le_of_not_gt (fun lt => not_lt.mpr hB ((hk' _ _ (d.marker_data n hn).current_at).mp lt)))
  have hiff := WyPto.Mountain.ColumnCopyData.band_candRow_iff d hn hm hnext
    (γ := z) (by rwa [he']) (fun j u hu hj => hhi.trans_le
      (le_of_not_gt (fun hlt => not_lt.mpr hj ((hk' j u hu).mpr hlt))))
  rw [hiff,he,he']
  constructor
  · rintro ⟨j,u,hu,h1,h2,hz⟩
    refine ⟨u.row,⟨_,hd,j,u,hu,rfl⟩,?_,(hk' j u hu).mp h2,hz⟩
    rw [← he]
    exact d.source_valid.rows_strict _ _ _ _ (d.marker_data m hm).current_at hu h1
  · rintro ⟨u,hu,h1,h2,hz⟩
    obtain ⟨j,y,hy,rfl⟩ := (rowIn_iff hd).mp hu
    refine ⟨j,y,hy,?_,(hk' j y hy).mpr h2,hz⟩
    rw [← he] at h1
    by_contra! hge
    rcases hge.eq_or_lt with eq | lt
    · rw [eq] at hy
      cases Option.some.inj (hy.symm.trans (d.marker_data m hm).current_at)
      exact lt_irrefl _ h1
    exact not_lt.mpr (d.source_valid.rows_strict _ _ _ _ hy (d.marker_data m hm).current_at lt).le h1

theorem lift_maximum (hU : CapTop p.reduced i (Row.bump C e) U) (hcu : C < U)
    (hck : C ≤ K) (hkb : K < Row.bump C e)
    (hrows : ∀ z, K < z → z < Row.bump C e →
      (RowIn D X z ↔ ∃ u, RowIn p.reduced i u ∧ C < u ∧ u < Row.bump C e ∧ z = Row.lift C K u)) :
    CapTop D X (Row.bump C e) (Row.lift C K U) := by
  have hh := (Row.lift_mem_interval hck hkb hcu.le hU.below).2
  have hlt : K < Row.lift C K U := by
    simpa using (Row.lift_strictMono (t := K) (le_refl C) hcu)
  refine ⟨(hrows _ hlt hh).mpr ⟨_,hU.mem,hcu,hU.below,rfl⟩,hh,?_⟩
  intro z hz hb
  rcases le_or_gt z K with h | h
  · exact h.trans hlt.le
  obtain ⟨u,hu,h1,h2,rfl⟩ := (hrows _ h hb).mp hz
  exact Row.lift_monotone h1.le (hU.max _ hu h2)

end WyPto.Cmp

#print axioms WyPto.Cmp.band_lift
