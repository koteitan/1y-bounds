import WyPto.Total.Prefix
import WyPto.Band.Rank

/-!
# The order type of the official ω-Y

The construction of Phyrion1343/WO-PTO-Lean (`OmegaY/Expansion/LegalDynamics.lean`,
`OmegaY/Expansion/GeneratedWellOrder.lean`, `OneYTruth/OmegaPTO/Native.lean`, Apache-2.0), with
the official expansion in place of the weak-magma expansion. The properties of the expansion that
it uses are proved in `WyPto.Total`:

* totality on legal sequences (`expand_total_legal`), legality of the output,
* `s[0]` is `s` without its last term, `[][n] = []`,
* `s[n] <_lex s` for `s ≠ []`, and `s[i]` is a prefix of `s[j]` for `i ≤ j`,
* the seed step `[1, m + 1][1] = [1, m]`,

and the expansion relation is well-founded (koteitan/wy-wo-por, `FinalStageF.wellFounded_step`).

The sequences generated from the seeds `[1, D + 2]` are well-ordered by `<_lex`, and on them
`<_lex` is the transitive closure of the expansion. The order type `omegaType` of the official
ω-Y is the supremum of the expansion ranks of the seeds, and so it is at most the order type of
the weak-magma ω-Y (`WyPto.Band.official_le_weak`).
-/

namespace WyPto.Dyn

open OmegaY OmegaY.Canonical Ordinal
open OmegaY.Expansion.Dynamics (Expr Lex lex_trans lex_asymm lex_trichotomy take seed
  seed_nonempty)

/-! ## The official expansion on legal sequences -/

/-- The official expansion, with legality packaged in its result. -/
noncomputable def next (s : Expr) (copies : Nat) : Expr :=
  let h := WyPto.Total.expand_total_legal s.property copies
  ⟨Classical.choose h, Official.Reconstruction.expand_legal (Classical.choose_spec h)⟩

theorem next_run (s : Expr) (copies : Nat) :
    Official.expand s.val copies = .ok (next s copies).val :=
  Classical.choose_spec (WyPto.Total.expand_total_legal s.property copies)

theorem next_eq_of_run {s : Expr} {copies : Nat} {values : List Nat}
    (hRun : Official.expand s.val copies = .ok values) : (next s copies).val = values :=
  Except.ok.inj ((next_run s copies).symm.trans hRun)

theorem next_zero (s : Expr) : (next s 0).val = s.val.take (s.val.length - 1) := by
  rw [next_eq_of_run (WyPto.Total.expand_zero s.property), List.dropLast_eq_take]

theorem next_empty {s : Expr} (hEmpty : s.val = []) (copies : Nat) : next s copies = s := by
  apply Subtype.ext
  have h := next_eq_of_run (s := s) (copies := copies)
    (by rw [hEmpty]; exact WyPto.Total.expand_nil copies)
  rw [h, hEmpty]

/-- Child-to-parent orientation, as required by `WellFounded`. -/
def Step (child parent : Expr) : Prop :=
  parent.val ≠ [] ∧ ∃ copies, next parent copies = child

abbrev Desc := Relation.TransGen Step

theorem step_wellFounded : WellFounded Step :=
  Subrelation.wf (r := InvImage WyPto.Band.OStep (fun s : Expr => s.val))
    (fun {a b} h => by
      obtain ⟨hn, copies, rfl⟩ := h
      exact ⟨hn, copies, next_run b copies⟩)
    (InvImage.wf _ WyPto.Band.ostep_wf)

theorem next_lex {s : Expr} (hNonempty : s.val ≠ []) (copies : Nat) :
    Lex (next s copies) s :=
  WyPto.Total.expand_lex_lt s.property hNonempty (next_run s copies)

theorem step_lex {a b : Expr} (h : Step a b) : Lex a b := by
  obtain ⟨hNonempty, copies, rfl⟩ := h
  exact next_lex hNonempty copies

/-- Forward finite execution, including zero steps but no empty self-loop. -/
inductive Path : Expr → Expr → Prop
  | refl (s : Expr) : Path s s
  | tail {root middle : Expr} (prior : Path root middle) (copies : Nat)
      (hNonempty : middle.val ≠ []) : Path root (next middle copies)

namespace Path

theorem single (s : Expr) (copies : Nat) : Path s (next s copies) := by
  by_cases h : s.val = []
  · rw [next_empty h]
    exact .refl _
  · exact .tail (.refl _) copies h

theorem of_step {a b : Expr} (h : Step b a) : Path a b := by
  obtain ⟨hn, copies, rfl⟩ := h
  exact .tail (.refl _) copies hn

theorem trans {a b c : Expr} (h : Path a b) (g : Path b c) : Path a c := by
  induction g with
  | refl => exact h
  | tail prior copies hn ih => exact .tail ih copies hn

theorem eq_or_desc {s t : Expr} (h : Path s t) : t = s ∨ Desc t s := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail middle prior copies hn ih =>
    have hs : Step (next middle copies) middle := ⟨hn, copies, rfl⟩
    rcases ih with he | hd
    · subst middle
      exact Or.inr (.single hs)
    · exact Or.inr ((Relation.TransGen.single hs).trans hd)

theorem eq_or_first_step {s t : Expr} (h : Path s t) :
    t = s ∨ ∃ first, Step first s ∧ Path first t := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail middle prior copies hn ih =>
    rcases ih with he | ⟨first, hf, hr⟩
    · subst middle
      exact Or.inr ⟨next s copies, ⟨hn, copies, rfl⟩, .refl _⟩
    · exact Or.inr ⟨first, hf, .tail hr copies hn⟩

theorem of_desc {s t : Expr} (h : Desc t s) : Path s t := by
  induction h with
  | single h => exact of_step h
  | tail prior h ih => exact (of_step h).trans ih

theorem acc {s t : Expr} (h : Path s t) (hs : Acc Step s) : Acc Step t := by
  rcases h.eq_or_desc with rfl | hd
  · exact hs
  · exact hs.inv_of_transGen hd

end Path

theorem desc_lex {a b : Expr} (h : Desc a b) : Lex a b := by
  induction h with
  | single h => exact step_lex h
  | tail prior h ih => exact lex_trans ih (step_lex h)

theorem path_take (s : Expr) (n : Nat) : Path s (take s n) := by
  have aux : ∀ m, ∀ t : Expr, t.val.length = m → Path t (take t n) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t hm
      by_cases hn : t.val.length ≤ n
      · have he : take t n = t := Subtype.ext (List.take_of_length_le hn)
        rw [he]
        exact .refl _
      · have hLen : (next t 0).val.length = t.val.length - 1 := by
          rw [next_zero]
          simp only [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
        have hNext := ih (next t 0).val.length (by omega) (next t 0) rfl
        have he : take (next t 0) n = take t n := by
          apply Subtype.ext
          change (next t 0).val.take n = t.val.take n
          rw [next_zero, List.take_take, Nat.min_eq_left (by omega : n ≤ t.val.length - 1)]
        rw [he] at hNext
        exact (Path.single t 0).trans hNext
  exact aux s.val.length s rfl

theorem next_prefix (s : Expr) {i j : Nat} (hOrder : i ≤ j) :
    List.IsPrefix (next s i).val (next s j).val :=
  WyPto.Total.expand_prefix hOrder (next_run s i) (next_run s j)

/-- Every earlier copy-count branch is reachable from every later branch. -/
theorem earlier_branch (s : Expr) {i j : Nat} (hOrder : i ≤ j) :
    Path (next s j) (next s i) := by
  have hTake : take (next s j) (next s i).val.length = next s i :=
    Subtype.ext (List.prefix_iff_eq_take.mp (next_prefix s hOrder)).symm
  rw [← hTake]
  exact path_take _ _

theorem seed_step (n : Nat) : next (seed (n + 1)) 1 = seed n := by
  apply Subtype.ext
  apply next_eq_of_run
  have h := WyPto.Total.expand_seed_one (n + 2) (by omega)
  rw [show n + 2 + 1 = n + 1 + 2 by omega] at h
  exact h

theorem seed_path (i j : Nat) (hOrder : i ≤ j) : Path (seed j) (seed i) := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact .refl _
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i
      exact .refl _
    · have hFirst := Path.single (seed (j + 1)) 1
      rw [seed_step] at hFirst
      exact hFirst.trans (ih (by omega))

/-- The sequences generated from a seed by the official expansion. -/
def Generated (s : Expr) : Prop := ∃ n, Path (seed n) s

abbrev GeneratedExpr := { s : Expr // Generated s }

theorem generated_seed (n : Nat) : Generated (seed n) := ⟨n, .refl _⟩

theorem Generated.next {s : Expr} (h : Generated s) (copies : Nat) :
    Generated (next s copies) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.trans (Path.single s copies)⟩

theorem Generated.take {s : Expr} (h : Generated s) (n : Nat) : Generated (take s n) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans (path_take s n)⟩

/-- With at least one copy, an input whose last term is at least `2` copies. -/
theorem copies_of_two_le {s : List Nat} {n : Nat} {R : Mountain}
    (hR : Official.expandDiagram s n = .ok R) (hn : n ≠ 0) (hne : s ≠ [])
    (hlast : 2 ≤ s.getLast hne) : s.length - 1 < R.size := by
  by_contra hx0
  obtain ⟨M, hM, hcases⟩ := Official.Reconstruction.expandDiagram_cases hR
  have hMs := Canonical.build_size hM
  rcases hcases with ⟨hs, _⟩ | ⟨_, col, t, hcol, ht, ⟨hdel, _⟩ | ⟨hτ, hn', root, _, hcr, hsz, _⟩⟩
  · exact hne hs
  · rcases hdel with h | h
    · have h1 := WyPto.Total.last_one_of_tau_zero hM hcol ht h
      have hpos := List.length_pos_iff.mpr hne
      rw [hMs, List.getElem?_eq_getElem (by omega)] at h1
      have : s.getLast hne = 1 := by rw [List.getLast_eq_getElem]; exact Option.some.inj h1
      omega
    · exact hn h
  · rw [hsz, Official.Reconstruction.sum_blocks hcr hn'] at hx0
    have : 1 ≤ n * (M.size - 1 - root.column) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn' (by omega))
    omega

/-- **Lowering the last term.** If `P ++ [v]` is generated and `v ≥ 2`, then `P ++ [v - 1]` is
generated: it is a prefix of `(P ++ [v])[1]` (`expand_decrement`). -/
theorem Generated.lower {s : Expr} (h : Generated s) {P : List Nat} {v : Nat}
    (hs : s.val = P ++ [v]) (hv : 2 ≤ v) :
    ∃ e : Expr, e.val = P ++ [v - 1] ∧ Generated e := by
  have hne : s.val ≠ [] := by rw [hs]; simp
  obtain ⟨R, hR, hvR⟩ := Official.Reconstruction.expand_ok (next_run s 1)
  have hlast : s.val.getLast hne = v := by simp [hs]
  have hx0 := copies_of_two_le hR one_ne_zero hne (by rw [hlast]; exact hv)
  have hpre := WyPto.Total.expand_decrement hR hvR hx0 hne
  have hdl : s.val.dropLast = P := by rw [hs]; simp
  rw [hdl, hlast] at hpre
  refine ⟨OmegaY.Expansion.Dynamics.take (Dyn.next s 1) (P.length + 1), ?_, (h.next 1).take _⟩
  change (Dyn.next s 1).val.take (P.length + 1) = P ++ [v - 1]
  obtain ⟨tail, htail⟩ := hpre
  rw [← htail, List.append_assoc, List.take_append, List.take_of_length_le (by simp),
    show P.length + 1 - P.length = 1 by omega]
  simp

/-! ## The well-order -/

theorem endpoints_comparable {root : Expr} (hAcc : Acc Step root) :
    ∀ {a b}, Path root a → Path root b → a = b ∨ Desc a b ∨ Desc b a := by
  induction hAcc with
  | intro s _ ih =>
    intro a b ha hb
    rcases ha.eq_or_first_step with he | ⟨p, hp, hap⟩
    · subst a
      rcases hb.eq_or_desc with he | hb'
      · exact Or.inl he.symm
      · exact Or.inr (Or.inr hb')
    rcases hb.eq_or_first_step with he | ⟨q, hq, hbq⟩
    · subst b
      rcases ha.eq_or_desc with he | ha'
      · exact Or.inl he
      · exact Or.inr (Or.inl ha')
    obtain ⟨i, hi⟩ := hp.2
    obtain ⟨j, hj⟩ := hq.2
    subst p
    subst q
    by_cases hij : i ≤ j
    · exact ih (next s j) hq ((earlier_branch s hij).trans hap) hbq
    · exact ih (next s i) hp hap ((earlier_branch s (by omega : j ≤ i)).trans hbq)

theorem descendants_order_iff {root a b : Expr} (hAcc : Acc Step root)
    (ha : Path root a) (hb : Path root b) : Lex a b ↔ Desc a b := by
  constructor
  · intro hlt
    rcases endpoints_comparable hAcc ha hb with he | hab | hba
    · subst a
      exact (lex_asymm hlt hlt).elim
    · exact hab
    · exact (lex_asymm hlt (desc_lex hba)).elim
  · exact desc_lex

theorem generated_common_root (a b : GeneratedExpr) :
    ∃ n, Path (seed n) a.val ∧ Path (seed n) b.val := by
  obtain ⟨i, hi⟩ := a.property
  obtain ⟨j, hj⟩ := b.property
  exact ⟨max i j, (seed_path i (max i j) (Nat.le_max_left _ _)).trans hi,
    (seed_path j (max i j) (Nat.le_max_right _ _)).trans hj⟩

theorem generated_order_iff (a b : GeneratedExpr) : Lex a.val b.val ↔ Desc a.val b.val := by
  obtain ⟨n, ha, hb⟩ := generated_common_root a b
  exact descendants_order_iff (step_wellFounded.apply (seed n)) ha hb

theorem generated_wellFounded : WellFounded (fun a b : GeneratedExpr => Lex a.val b.val) :=
  Subrelation.wf (r := InvImage Desc (fun s : GeneratedExpr => s.val))
    (fun {a b} h => (generated_order_iff a b).mp h)
    (InvImage.wf (fun s : GeneratedExpr => s.val) step_wellFounded.transGen)

/-- The lexicographic order on the sequences generated by the official expansion. -/
def Before (s t : GeneratedExpr) := Lex s.val t.val

instance generated_order : IsWellOrder GeneratedExpr Before where
  wf := generated_wellFounded
  trichotomous a b hab hba := by
    rcases lex_trichotomy a.val b.val with h | h | h
    · exact (hab h).elim
    · exact Subtype.ext h
    · exact (hba h).elim

/-! ## Ranks -/

/-- **The order type of the official ω-Y.** -/
noncomputable def omegaType : Ordinal.{0} := type Before
noncomputable def rho (s : GeneratedExpr) : Ordinal.{0} := typein Before s
def root (D : Nat) : GeneratedExpr := ⟨seed D, generated_seed D⟩
noncomputable def b (D : Nat) : Ordinal.{0} := rho (root D)

noncomputable def child (s : GeneratedExpr) (n : Nat) : GeneratedExpr :=
  ⟨next s.val n, s.property.next n⟩

theorem rho_lt (s : GeneratedExpr) : rho s < omegaType := typein_lt_type _ _

theorem rho_lt_iff (s t : GeneratedExpr) : rho s < rho t ↔ Desc s.val t.val :=
  (typein_lt_typein Before).trans (generated_order_iff s t)

theorem below {a : Ordinal.{0}} {s : GeneratedExpr} (h : a < rho s) :
    ∃ t : GeneratedExpr, rho t = a ∧ Desc t.val s.val := by
  obtain ⟨t, rfl⟩ := typein_surj Before (h.trans (rho_lt s))
  exact ⟨t, rfl, (rho_lt_iff t s).mp h⟩

theorem rho_le_path {s t : GeneratedExpr} (h : Path s.val t.val) : rho t ≤ rho s := by
  rcases h.eq_or_desc with e | l
  · exact (congrArg rho (Subtype.ext e)).le
  · exact ((rho_lt_iff _ _).mpr l).le

theorem child_lt (s : GeneratedExpr) (h : s.val.val ≠ []) (n : Nat) :
    rho (child s n) < rho s :=
  (rho_lt_iff _ _).mpr (.single ⟨h, n, rfl⟩)

theorem first_cofinal (s : GeneratedExpr) (h : s.val.val ≠ []) :
    IsLUB (Set.range (fun n => Order.succ (rho (child s n)))) (rho s) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact Order.succ_le_iff.mpr (child_lt s h i)
  · intro c hc
    apply le_of_forall_lt
    intro a l
    obtain ⟨t, rfl, p⟩ := below l
    rcases (Path.of_desc p).eq_or_first_step with e | ⟨x, ⟨_, n, rfl⟩, q⟩
    · exact (ne_of_lt l (congrArg rho (Subtype.ext e))).elim
    · exact lt_of_lt_of_le (Order.lt_succ_of_le (rho_le_path (s := child s n) (t := t) q))
        (hc ⟨n, rfl⟩)

theorem b_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (rho_lt_iff _ _).mpr (.single ⟨seed_nonempty _, 1, seed_step _⟩)

theorem seeds_cofinal (offset : Nat) :
    IsLUB (Set.range (fun n => b (n + offset))) omegaType := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (rho_lt (root _)).le
  · intro c hc
    apply le_of_forall_lt
    intro a h
    obtain ⟨s, rfl⟩ := typein_surj Before h
    obtain ⟨i, p⟩ := s.property
    exact lt_of_lt_of_le ((rho_le_path (s := root i) (t := s) p).trans_lt
      (b_strict (show i < i + 1 + offset by omega))) (hc ⟨i + 1, rfl⟩)

theorem omegaType_eq : omegaType = ⨆ K : Nat, b (K + 1) :=
  (seeds_cofinal 1).ciSup_eq.symm

/-! ## The order type and the expansion rank -/

theorem rho_empty (s : GeneratedExpr) (h : s.val.val = []) : rho s = 0 := by
  rw [← nonpos_iff_eq_zero]
  by_contra hpos
  obtain ⟨t, _, hd⟩ := below (lt_of_not_ge hpos)
  have hl : List.Lex (· < ·) t.val.val s.val.val := desc_lex hd
  rw [h] at hl
  exact List.not_lex_nil hl

/-- **The rank of a generated sequence in `<_lex` is its rank in the official expansion.** -/
theorem rho_eq_officialRank :
    ∀ (e : Expr) (h : Generated e), rho ⟨e, h⟩ = WyPto.Band.officialRank e.val := by
  intro e
  induction e using step_wellFounded.induction with
  | _ e ih =>
  intro h
  by_cases he : e.val = []
  · rw [rho_empty ⟨e, h⟩ he]
    symm
    rw [← nonpos_iff_eq_zero]
    apply WyPto.Band.officialRank_le
    intro t ht
    exact absurd he ht.1
  have hchild : ∀ n, rho (child ⟨e, h⟩ n) = WyPto.Band.officialRank (next e n).val :=
    fun n => ih (next e n) ⟨he, n, rfl⟩ (h.next n)
  apply le_antisymm
  · apply (first_cofinal ⟨e, h⟩ he).2
    rintro _ ⟨n, rfl⟩
    apply Order.succ_le_of_lt
    rw [hchild n]
    exact WyPto.Band.officialRank_lt ⟨he, n, next_run e n⟩
  · apply WyPto.Band.officialRank_le
    intro t ht
    obtain ⟨_, n, hrun⟩ := ht
    rw [← next_eq_of_run hrun, ← hchild n]
    exact child_lt ⟨e, h⟩ he n

theorem b_eq_officialRank (D : Nat) : b D = WyPto.Band.officialRank [1, D + 2] :=
  rho_eq_officialRank (seed D) (generated_seed D)

theorem officialRank_seed_le (n : Nat) : WyPto.Band.officialRank [1, n] ≤ omegaType := by
  rcases n with _ | _ | D
  · -- `[1, 0]` is not legal, so it has no expansion
    apply WyPto.Band.officialRank_le
    intro t ht
    exfalso
    obtain ⟨_, k, hrun⟩ := ht
    obtain ⟨R, hR, _⟩ := Official.Reconstruction.expand_ok hrun
    obtain ⟨M, hM, _⟩ := Official.Reconstruction.expandDiagram_cases hR
    have hL := build_success_legal hM
    rcases hL with h | ⟨rest, h, hpos⟩
    · cases h
    · simp only [List.cons.injEq, true_and] at h
      subst h
      exact absurd (hpos 0 (by simp)) (by omega)
  · -- `[1, 1] = [1, 2][1]`
    have h1 : WyPto.Band.officialRank [1, 1] < WyPto.Band.officialRank [1, 2] :=
      WyPto.Band.officialRank_lt ⟨by simp, 1, WyPto.Total.expand_seed_one 1 (by omega)⟩
    exact (h1.trans ((b_eq_officialRank 0).symm.trans_lt (rho_lt (root 0)))).le
  · exact ((b_eq_officialRank D).symm.trans_lt (rho_lt (root D))).le

/-- **The order type of the official ω-Y is the supremum of the expansion ranks of the seeds
`[1, n]`.** -/
theorem omegaType_eq_officialRank :
    omegaType = ⨆ n : Nat, WyPto.Band.officialRank [1, n] := by
  apply le_antisymm
  · rw [omegaType_eq]
    apply Ordinal.iSup_le
    intro K
    rw [b_eq_officialRank]
    exact Ordinal.le_iSup (fun n => WyPto.Band.officialRank [1, n]) (K + 1 + 2)
  · exact Ordinal.iSup_le officialRank_seed_le

/-- **The official ω-Y is at most the weak-magma ω-Y**, as order types of the generated
sequences under `<_lex`. -/
theorem omegaType_le_weak : omegaType ≤ OmegaY.PTO.omegaType := by
  rw [omegaType_eq_officialRank]
  exact WyPto.Band.official_le_weak

end WyPto.Dyn

#print axioms WyPto.Dyn.generated_order
#print axioms WyPto.Dyn.rho_eq_officialRank
#print axioms WyPto.Dyn.omegaType_eq_officialRank
#print axioms WyPto.Dyn.omegaType_le_weak
#print axioms WyPto.Dyn.Generated.lower
