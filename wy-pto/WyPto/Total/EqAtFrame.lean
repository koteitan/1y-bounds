import WyPto.Total.WTie
import WyPto.Mountain.Threshold

/-!
# An equality of the search at threshold `v + 1`, in frame terms (plan for `HypTieD1`, step 1)

If the search from `u` at threshold `v(u) + 1` meets a node `z` of value `v(u)`, then `z` is the
last record of the father search of `u`: `P(z) = P(u)`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Geometry

theorem hit_unique {F : Frame} {T : Nat} {u p p' : F.Node} (h : Frame.Hit F T u p)
    (h' : Frame.Hit F T u p') : p = p' := by
  induction h generalizing p' with
  | here hpos hsmall =>
    cases h' with
    | here _ _ => rfl
    | next hrej _ _ => exact absurd ⟨hpos, hsmall⟩ hrej
  | next hrej hQ rest ih =>
    cases h' with
    | here hpos hsmall => exact absurd ⟨hpos, hsmall⟩ hrej
    | next _ hQ' rest' =>
      rw [hQ] at hQ'
      obtain rfl := Option.some.inj hQ'
      exact ih rest'

/-- **An equality is the last record.** -/
theorem eqAt_frame {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    (u par : (Frame.ofMountain M).Node) (hP : (Frame.ofMountain M).P u = some par)
    {r : Ref} {rc : Cell}
    (hf : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) = .ok r)
    (hrc : cellAt M r = .ok rc) (hv : rc.value = (Frame.ofMountain M).value u) :
    ∃ z : (Frame.ofMountain M).Node, Frame.ref z = r ∧
      (Frame.ofMountain M).value z = (Frame.ofMountain M).value u ∧
      (Frame.ofMountain M).P z = some par := by
  have h := Executable.findParentAux_toOption hF ((Frame.ofMountain M).value u + 1) u.1.val u
  rw [hf] at h
  obtain ⟨q, hQ, hHit⟩ := (Frame.P_iff hF).mp hP
  rw [hQ] at h
  simp only [Except.toOption, Option.bind_some] at h
  cases hs : (Frame.ofMountain M).seek ((Frame.ofMountain M).value u + 1) u.1.val q with
  | none => rw [hs] at h; simp at h
  | some z =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hz := Frame.seek_sound hs
    have hvz : (Frame.ofMountain M).value z = (Frame.ofMountain M).value u := by
      have h1 := cellAt_frame_node M z
      rw [← h, hrc] at h1
      rw [← hv]
      exact congrArg Cell.value (Except.ok.inj h1).symm
    refine ⟨z, h.symm, hvz, ?_⟩
    obtain ⟨r', hwide, hsmall⟩ := hHit.loosen (Nat.le_succ _)
    obtain rfl := hit_unique hz hwide
    cases hsmall with
    | here hpos hlt => omega
    | next hrej hQz rest =>
      exact (Frame.P_iff hF).mpr ⟨_, hQz, by rw [hvz]; exact rest⟩

/-- `eqAt_frame` with the path: the node where the equality search stops lies on the `P` chain
from the first candidate. -/
theorem eqAt_frame_path {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    (u par : (Frame.ofMountain M).Node) (hP : (Frame.ofMountain M).P u = some par)
    {r : Ref} {rc : Cell}
    (hf : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) = .ok r)
    (hrc : cellAt M r = .ok rc) (hv : rc.value = (Frame.ofMountain M).value u) :
    ∃ q z : (Frame.ofMountain M).Node, (Frame.ofMountain M).Q u = some q ∧
      Frame.ParentPath (Frame.ofMountain M) q z ∧ Frame.ref z = r ∧
      (Frame.ofMountain M).value z = (Frame.ofMountain M).value u ∧
      (Frame.ofMountain M).P z = some par := by
  obtain ⟨z, hzr, hvz, hPz⟩ := eqAt_frame hF u par hP hf hrc hv
  have h := Executable.findParentAux_toOption hF ((Frame.ofMountain M).value u + 1) u.1.val u
  rw [hf] at h
  obtain ⟨q, hQ, _⟩ := (Frame.P_iff hF).mp hP
  rw [hQ] at h
  simp only [Except.toOption, Option.bind_some] at h
  cases hs : (Frame.ofMountain M).seek ((Frame.ofMountain M).value u + 1) u.1.val q with
  | none => rw [hs] at h; simp at h
  | some z0 =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hz0 := Frame.seek_sound hs
    have he : z0 = z := Executable.ref_injective _ (h.symm.trans hzr.symm)
    subst he
    have hqpos : 0 < (Frame.ofMountain M).value q :=
      hF.real_positive q (Frame.Q_real hF (Frame.real_of_value_pos hF
        ((Frame.P_value hF hP).1.trans (Frame.P_value hF hP).2)) hQ)
    exact ⟨q, z0, hQ, hz0.parentPath hF hqpos, hzr, hvz, hPz⟩

/-- **The search at threshold `v + 1`.** It stops at the father, or at a node `z` of value
`v(u)` with `P(z) = P(u)` (the last record). -/
theorem search_succ_frame {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    (u par : (Frame.ofMountain M).Node) (hP : (Frame.ofMountain M).P u = some par) :
    ∃ z : (Frame.ofMountain M).Node,
      findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) =
        .ok (Frame.ref z) ∧
      (z = par ∨ ((Frame.ofMountain M).value z = (Frame.ofMountain M).value u ∧
        (Frame.ofMountain M).P z = some par)) := by
  obtain ⟨q, hQ, hHit⟩ := (Frame.P_iff hF).mp hP
  obtain ⟨z, hwide, hsmall⟩ := hHit.loosen (Nat.le_succ _)
  have hrun := hwide.run hF u.1.val (Frame.Q_column_lt hF hQ)
  have h := Executable.findParentAux_toOption hF ((Frame.ofMountain M).value u + 1) u.1.val u
  rw [hQ] at h
  simp only [Option.bind_some, hrun, Option.map_some] at h
  have hok : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) =
      .ok (Frame.ref z) := by
    cases he : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) with
    | error e => rw [he] at h; simp [Except.toOption] at h
    | ok x => rw [he] at h; simp only [Except.toOption, Option.some.injEq] at h; rw [h]
  refine ⟨z, hok, ?_⟩
  cases hsmall with
  | here _ _ => exact Or.inl rfl
  | next hrej hQz rest =>
    have hres := hwide.result
    have hvz : (Frame.ofMountain M).value z = (Frame.ofMountain M).value u := by
      by_contra hne
      exact hrej ⟨hres.1, by omega⟩
    exact Or.inr ⟨hvz, (Frame.P_iff hF).mpr ⟨_, hQz, by rw [hvz]; exact rest⟩⟩

/-- A first hit at threshold `T` from `q` lies on the `P` chain from `q`, at or before every
chain node of value in `(0, T)`. -/
theorem hit_on_chain {F : Frame} (hF : F.Ordered) {T : Nat} {q z h : F.Node}
    (path : Frame.ParentPath F q z) (hz : 0 < F.value z ∧ F.value z < T)
    (hit : Frame.Hit F T q h) : Frame.ParentPath F q h ∧ Frame.ParentPath F h z := by
  induction path generalizing h with
  | refl u =>
    cases hit with
    | here _ _ => exact ⟨.refl _, .refl _⟩
    | next hrej _ _ => exact absurd hz hrej
  | @cons u q1 p hp rest ih =>
    cases hit with
    | here _ _ => exact ⟨.refl _, .cons hp rest⟩
    | @next _ q' _ hrej hQ' rest' =>
      obtain ⟨q'', hQ'', hHit⟩ := (Frame.P_iff hF).mp hp
      rw [hQ'] at hQ''
      obtain rfl := Option.some.inj hQ''
      have hpos := (Frame.P_value hF hp)
      have hle : T ≤ F.value u := by
        by_contra hn
        exact hrej ⟨by omega, by omega⟩
      obtain ⟨y, hy, hyT⟩ := rest'.loosen hle
      obtain rfl := hit_unique hHit hy
      obtain ⟨h1, h2⟩ := ih hz hyT
      exact ⟨.cons hp h1, h2⟩

/-- Two nodes of one `P` chain are comparable along it. -/
theorem chain_comparable {F : Frame} {q z z' : F.Node} (path : Frame.ParentPath F q z)
    (path' : Frame.ParentPath F q z') :
    Frame.ParentPath F z z' ∨ Frame.ParentPath F z' z := by
  induction path generalizing z' with
  | refl u => exact Or.inl path'
  | @cons u q1 p hp rest ih =>
    cases path' with
    | refl _ => exact Or.inr (.cons hp rest)
    | cons hp' rest' =>
      rw [hp] at hp'
      obtain rfl := Option.some.inj hp'
      exact ih rest'

/-- On one `P` chain, the node right before a given father is unique. -/
theorem chain_same_parent {F : Frame} (hF : F.Ordered) {q z z' par : F.Node}
    (path : Frame.ParentPath F q z) (path' : Frame.ParentPath F q z')
    (hz : F.P z = some par) (hz' : F.P z' = some par) : z = z' := by
  have key : ∀ {a b : F.Node}, Frame.ParentPath F a b → F.P a = some par → F.P b = some par →
      a = b := by
    intro a b hab ha hb
    cases hab with
    | refl _ => rfl
    | cons hp rest =>
      rw [ha] at hp
      obtain rfl := Option.some.inj hp
      have h1 := rest.column_le hF
      have h2 := Frame.P_column_lt hF hb
      omega
  rcases chain_comparable path path' with h | h
  · exact key h hz hz'
  · exact (key h hz' hz).symm

/-- **The last record decides the equality.** If the last record `z` (on the `P` chain from
`Q(u)`, with `P(z) = P(u)`) has the value of `u`, the search at threshold `v(u) + 1` stops at
`z`. -/
theorem search_succ_of_record {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    {u par q z : (Frame.ofMountain M).Node} (hP : (Frame.ofMountain M).P u = some par)
    (hQ : (Frame.ofMountain M).Q u = some q) (path : Frame.ParentPath (Frame.ofMountain M) q z)
    (hz : (Frame.ofMountain M).P z = some par)
    (hv : (Frame.ofMountain M).value z = (Frame.ofMountain M).value u) :
    findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) =
      .ok (Frame.ref z) := by
  obtain ⟨h, hok, hcase⟩ := search_succ_frame hF u par hP
  obtain ⟨q0, hQ0, hHit⟩ := (Frame.P_iff hF).mp hP
  rw [hQ] at hQ0
  obtain rfl := Option.some.inj hQ0
  obtain ⟨r', hwide, _⟩ := hHit.loosen (Nat.le_succ _)
  have hrun := hwide.run hF u.1.val (Frame.Q_column_lt hF hQ)
  have hzpos := (Frame.P_value hF hz).1
  have hzv : 0 < (Frame.ofMountain M).value z := by
    have := Frame.P_value hF hz; omega
  obtain ⟨_, h2⟩ := hit_on_chain hF path ⟨hzv, by omega⟩ hwide
  have hres := hwide.result
  have hle := h2.value_le hF
  have heq : r' = z := by
    cases h2 with
    | refl _ => rfl
    | cons hp rest =>
      have := rest.value_le hF
      have := (Frame.P_value hF hp).2
      omega
  subst heq
  have h0 := Executable.findParentAux_toOption hF ((Frame.ofMountain M).value u + 1) u.1.val u
  rw [hQ] at h0
  simp only [Option.bind_some, hrun, Option.map_some] at h0
  cases he : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) with
  | error e => rw [he] at h0; simp [Except.toOption] at h0
  | ok x => rw [he] at h0; simp only [Except.toOption, Option.some.injEq] at h0; rw [h0]

/-- If the last record has a larger value, the search at threshold `v(u) + 1` meets no node of
value `v(u)`. -/
theorem no_eq_of_record {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    {u par q z : (Frame.ofMountain M).Node} (hu : Frame.Real u)
    (hP : (Frame.ofMountain M).P u = some par)
    (hQ : (Frame.ofMountain M).Q u = some q) (path : Frame.ParentPath (Frame.ofMountain M) q z)
    (hz : (Frame.ofMountain M).P z = some par)
    (hv : (Frame.ofMountain M).value u < (Frame.ofMountain M).value z)
    {r : Ref} {rc : Cell}
    (hf : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) = .ok r)
    (hrc : cellAt M r = .ok rc) : rc.value ≠ (Frame.ofMountain M).value u := by
  intro hrv
  obtain ⟨z', hz'r, hvz', hPz'⟩ := eqAt_frame hF u par hP hf hrc hrv
  -- `z'` is the first hit at threshold `v + 1` from `q`
  have h := Executable.findParentAux_toOption hF ((Frame.ofMountain M).value u + 1) u.1.val u
  rw [hf, hQ] at h
  simp only [Except.toOption, Option.bind_some] at h
  cases hs : (Frame.ofMountain M).seek ((Frame.ofMountain M).value u + 1) u.1.val q with
  | none => rw [hs] at h; simp at h
  | some y =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hyz : y = z' := Executable.ref_injective _ (h.symm.trans hz'r.symm)
    subst hyz
    have hit := Frame.seek_sound hs
    have hq := Frame.Q_real hF hu hQ
    have hqpos : 0 < (Frame.ofMountain M).value q := by
      have := path.value_le hF
      have := (Frame.P_value hF hz).1
      omega
    have path' := Frame.Hit.parentPath hF hqpos hit
    have := chain_same_parent hF path path' hz hPz'
    subst this
    omega

end WyPto.Chain

#print axioms WyPto.Chain.hit_unique
#print axioms WyPto.Chain.eqAt_frame
#print axioms WyPto.Chain.search_succ_frame
#print axioms WyPto.Chain.hit_on_chain
#print axioms WyPto.Chain.chain_same_parent
#print axioms WyPto.Chain.search_succ_of_record
#print axioms WyPto.Chain.no_eq_of_record
#print axioms WyPto.Chain.eqAt_frame_path
