import WyPto.Total.Chain
import WyPto.Mountain.BoundaryColumn
import OmegaY.Expansion.PrefixLexDynamics

/-!
# The top of the chain (notes/41-lean.md §1, notes/17-ud.md Lemma 10.66 and Proposition 10.67)

`HypE` follows from two statements:

* `Hyp66` (17-ud, Lemma 10.66): for an official-generated `v`, `v[m]_weak ≤ v[m]_off`. Unlike
  `HypD`, `v` is not assumed to be weak-generated.
* `HypUD` (17-ud, Proposition 10.67, with the marker rule replaced by the weak rule, which agree
  on legal sequences by 18-mkleaf Lemma 10.69): for `u = s[k]_weak`, a position `p` below the last
  one, and `v = (u₀, …, u_{p-1}, u_p + 1)` official-generated with `v ≤ s`, some `v[m]_weak` is
  at least `u`.

At the last position `p = |u| - 1`, `u` is `v` with the last value lowered by one, which is a
prefix of `v[1]_weak` (`Preparation.decremented_prefix_of_expand`), so `Hyp66` alone suffices.
-/

namespace WyPto.Chain

open WyPto.Dyn
open OmegaY.Expansion.Dynamics (Expr Lex lex_trans lex_asymm lex_trichotomy)

/-- **Lemma 10.66** (17-ud), as a hypothesis. -/
def Hyp66 : Prop :=
  ∀ (v : Expr), Generated v → ∀ m, ¬ Lex (next v m) (OmegaY.Expansion.Dynamics.next v m)

/-- **Proposition 10.67** (17-ud, (UD) for the weak rule), as a hypothesis. -/
def HypUD : Prop :=
  ∀ (s : Expr), OmegaY.Expansion.Dynamics.Generated s → Generated s →
    ∀ (k p : Nat) (hp : p + 1 < (OmegaY.Expansion.Dynamics.next s k).val.length) (v : Expr),
      v.val = (OmegaY.Expansion.Dynamics.next s k).val.take p ++
        [(OmegaY.Expansion.Dynamics.next s k).val[p] + 1] →
      Generated v → (Lex v s ∨ v = s) →
      ∃ m, ¬ Lex (OmegaY.Expansion.Dynamics.next v m) (OmegaY.Expansion.Dynamics.next s k)

theorem hypD_of_66 (h : Hyp66) : HypD := fun s _ hso k => h s hso k

/-- Lemma 10.66 for `m ≥ 1` only. -/
def Hyp66pos : Prop :=
  ∀ (v : Expr), Generated v → ∀ m, 0 < m → ¬ Lex (next v m) (OmegaY.Expansion.Dynamics.next v m)

/-- With zero copies both expansions delete the last value. -/
theorem hyp66_of_pos (h : Hyp66pos) : Hyp66 := by
  intro v hv m
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    have he : next v 0 = OmegaY.Expansion.Dynamics.next v 0 := by
      apply Subtype.ext
      rw [next_zero, OmegaY.Expansion.Dynamics.next_zero]
    rw [he]
    intro hl
    exact lex_asymm hl hl
  · exact h v hv m hm

/-- **(UD_mk)** (17-ud §5) for the weak rule, on weak-generated sequences: for `1 ≤ y < |u| - 1`
some `(u↑y)[m]_weak` is at least `u`. -/
def HypUDw : Prop :=
  ∀ (u : Expr), OmegaY.Expansion.Dynamics.Generated u →
    ∀ (y : Nat) (hy : y + 1 < u.val.length) (v : Expr), 1 ≤ y →
      v.val = u.val.take y ++ [u.val[y] + 1] →
      ∃ m, ¬ Lex (OmegaY.Expansion.Dynamics.next v m) u

/-- Position `0` never gives a legal `u↑0`, since `u₀ = 1`. -/
theorem pos_of_bump_legal (u v : Expr) (hu : 0 < u.val.length)
    (hv : v.val = u.val.take 0 ++ [u.val[0] + 1]) : False := by
  have hv' := v.property
  rcases u.property with h | ⟨rest, hrest, _⟩
  · simp [h] at hu
  · have h0 : u.val[0] = 1 := by simp only [hrest, List.getElem_cons_zero]
    rw [hv, h0] at hv'
    rcases hv' with h | ⟨rest', hrest', _⟩
    · simp at h
    · simp at hrest'

theorem hypUD_of_UDw (h : HypUDw) : HypUD := by
  intro s hsw _ k p hp v hv _ _
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · subst h0
    exact (pos_of_bump_legal _ v (by omega) hv).elim
  · exact h _ (hsw.next k) p hp v hpos hv

theorem not_lex_append (a t : List Nat) : ¬ List.Lex (· < ·) (a ++ t) a := by
  induction a with
  | nil => intro h; cases h
  | cons x a ih =>
    intro h
    cases h with
    | cons h => exact ih h
    | rel h => exact lt_irrefl _ h

theorem not_lex_of_prefix {a b : Expr} (h : List.IsPrefix a.val b.val) : ¬ Lex b a := by
  obtain ⟨t, ht⟩ := h
  change ¬ List.Lex (· < ·) b.val a.val
  rw [← ht]
  exact not_lex_append a.val t

theorem not_lex_chain {a b c : Expr} (hab : ¬ Lex a b) (hbc : ¬ Lex b c) : ¬ Lex a c := by
  intro hac
  rcases lex_trichotomy a b with h | h | h
  · exact hab h
  · subst h
    exact hbc hac
  · exact hbc (lex_trans h hac)

/-- At the last position, `u` is a prefix of `v[1]_weak`. -/
theorem last_position (u v : Expr) {p : Nat} (hp : p < u.val.length)
    (hlast : p + 1 = u.val.length) (hv : v.val = u.val.take p ++ [u.val[p] + 1]) :
    ¬ Lex (OmegaY.Expansion.Dynamics.next v 1) u := by
  have hpos : 0 < u.val[p] := by
    rcases u.property with h | ⟨rest, hrest, hrpos⟩
    · simp [h] at hp
    · have hget : u.val[p] = (1 :: rest)[p]'(by rw [← hrest]; exact hp) := by
        simp only [hrest]
      rw [hget]
      cases p with
      | zero => simp
      | succ q =>
        simp only [List.getElem_cons_succ]
        exact hrpos _ (List.getElem_mem _)
  have hLast : 1 < u.val[p] + 1 := by omega
  have hLegal : OmegaY.Canonical.Legal (u.val.take p ++ [u.val[p] + 1]) := hv ▸ v.property
  obtain ⟨middle, hfront, hmid⟩ := WyPto.Mountain.front_cons_of_legal hLegal hLast
  obtain ⟨prep⟩ := OmegaY.Expansion.preparation_total middle (u.val[p] + 1) hmid hLast
  have hRun : OmegaY.Expansion.expand ((1 :: middle) ++ [u.val[p] + 1]) 1 =
      .ok (OmegaY.Expansion.Dynamics.next v 1).val := by
    have h := OmegaY.Expansion.Dynamics.next_run v 1
    rw [hv, hfront] at h
    exact h
  have hpre := prep.decremented_prefix_of_expand hLast Nat.one_pos hRun
  rw [← hfront, Nat.add_sub_cancel] at hpre
  have hu : u.val.take p ++ [u.val[p]] = u.val := by
    have h1 : u.val.take p ++ u.val.drop p = u.val := List.take_append_drop p u.val
    rw [List.drop_eq_getElem_cons hp, List.drop_eq_nil_of_le (by omega)] at h1
    exact h1
  rw [hu] at hpre
  exact not_lex_of_prefix hpre

/-- **The top of the chain**: `HypE` from Lemma 10.66 and Proposition 10.67. -/
theorem hypE_of_66_UD (h66 : Hyp66) (hUD : HypUD) : HypE := by
  intro s hsw hso k p hp v hv hvg hvs
  by_cases hlt : p + 1 < (OmegaY.Expansion.Dynamics.next s k).val.length
  · obtain ⟨m, hm⟩ := hUD s hsw hso k p hlt v hv hvg hvs
    exact ⟨m, not_lex_chain (h66 v hvg m) hm⟩
  · exact ⟨1, not_lex_chain (h66 v hvg 1)
      (last_position (OmegaY.Expansion.Dynamics.next s k) v hp (by omega) hv)⟩

/-- **Under Lemma 10.66 and Proposition 10.67, the official ω-Y and the weak-magma ω-Y have the
same order type.** -/
theorem omegaType_eq_weak_of_66_UD (h66 : Hyp66) (hUD : HypUD) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak (hypE_of_66_UD h66 hUD)

/-- **Under Lemma 10.66 and (UD_mk) on weak-generated sequences (Proposition 10.67), the two
order types are equal.** -/
theorem omegaType_eq_weak_of_66_UDw (h66 : Hyp66) (hUDw : HypUDw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66_UD h66 (hypUD_of_UDw hUDw)

/-! ## The induction of Proposition 10.67 -/

/-- (UD_mk) for one sequence `u`, weak rule. -/
def UDprop (u : Expr) : Prop :=
  ∀ (y : Nat) (hy : y + 1 < u.val.length) (v : Expr), 1 ≤ y →
    v.val = u.val.take y ++ [u.val[y] + 1] →
    ∃ m, ¬ Lex (OmegaY.Expansion.Dynamics.next v m) u

/-- The step of Proposition 10.67 that needs the frames `W_k` (17-ud §3): a weak expansion with
at least one copy of a sequence whose last value exceeds `1`. -/
def HypUDstep : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → UDprop z →
    ∀ (n : Nat), 0 < n → ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      UDprop (OmegaY.Expansion.Dynamics.next z n)

theorem UDprop.seed (n : Nat) : UDprop (OmegaY.Expansion.Dynamics.seed n) := by
  intro y hy v hy1 _
  simp [OmegaY.Expansion.Dynamics.seed] at hy
  omega

/-- Deleting the last value keeps (UD_mk) (17-ud, proof of Proposition 10.67: `u↑y = z↑y` and
`u ≤ z`). -/
theorem UDprop.of_dropLast {z u : Expr} (hz : UDprop z)
    (hu : u.val = z.val.take (z.val.length - 1)) : UDprop u := by
  intro y hy v hy1 hv
  have hlen : u.val.length = z.val.length - 1 := by rw [hu, List.length_take]; omega
  have hyz : y + 1 < z.val.length := by omega
  have htake : u.val.take y = z.val.take y := by
    rw [hu, List.take_take]
    congr 1
    omega
  have hget : u.val[y] = z.val[y] := by
    simp only [hu, List.getElem_take]
  have hv' : v.val = z.val.take y ++ [z.val[y] + 1] := by rw [hv, htake, hget]
  obtain ⟨m, hm⟩ := hz y hyz v hy1 hv'
  refine ⟨m, fun hl => ?_⟩
  have hpre : List.IsPrefix u.val z.val := by
    rw [hu]
    exact List.take_prefix _ _
  rcases lex_trichotomy u z with h | h | h
  · exact hm (lex_trans hl h)
  · subst h
    exact hm hl
  · exact not_lex_of_prefix hpre h

theorem hypUDw_of_step (h : HypUDstep) : HypUDw := by
  intro u hu
  obtain ⟨N, hpath⟩ := hu
  suffices UDprop u from this
  induction hpath with
  | refl => exact UDprop.seed N
  | @tail middle prior copies hNonempty ih =>
    have hgen : OmegaY.Expansion.Dynamics.Generated middle := ⟨N, prior⟩
    by_cases htriv : middle.val.getLast? = some 1 ∨ copies = 0
    · apply UDprop.of_dropLast ih
      exact OmegaY.Expansion.Dynamics.next_eq_of_run
        (OmegaY.Expansion.expand_delete_of_trivial middle.property copies (Or.inr htriv))
    · push Not at htriv
      obtain ⟨hlast1, hcopies⟩ := htriv
      obtain ⟨front, last, hfl⟩ : ∃ front last, middle.val = front ++ [last] :=
        ⟨middle.val.dropLast, middle.val.getLast hNonempty,
          (List.dropLast_append_getLast hNonempty).symm⟩
      have hlastpos : 0 < last := by
        rcases middle.property with h0 | ⟨rest, hrest, hpos⟩
        · exact absurd h0 hNonempty
        · cases front with
          | nil =>
            simp only [List.nil_append] at hfl
            rw [hrest] at hfl
            simp only [List.cons.injEq] at hfl
            omega
          | cons a f =>
            rw [hrest] at hfl
            simp only [List.cons_append, List.cons.injEq] at hfl
            exact hpos last (by rw [hfl.2]; simp)
      have hne1 : last ≠ 1 := by
        intro h1
        apply hlast1
        rw [hfl, h1]
        simp
      exact h middle hgen ih copies (Nat.pos_of_ne_zero hcopies) front last hfl (by omega)

/-! ## Positions up to `x₀` in the step (17-ud, Proposition 10.67; 40-review Corollary 10.311) -/

/-- `u = z[n]_weak` begins with `front ++ [last - 1]`. -/
theorem prefix_of_next (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (hlast : 1 < last) {n : Nat} (hn : 0 < n) :
    List.IsPrefix (front ++ [last - 1]) (OmegaY.Expansion.Dynamics.next z n).val := by
  have hLegal : OmegaY.Canonical.Legal (front ++ [last]) := hz ▸ z.property
  obtain ⟨middle, hfront, hmid⟩ := WyPto.Mountain.front_cons_of_legal hLegal hlast
  obtain ⟨prep⟩ := OmegaY.Expansion.preparation_total middle last hmid hlast
  have hRun : OmegaY.Expansion.expand ((1 :: middle) ++ [last]) n =
      .ok (OmegaY.Expansion.Dynamics.next z n).val := by
    have h := OmegaY.Expansion.Dynamics.next_run z n
    rw [hz, hfront] at h
    exact h
  have hpre := prep.decremented_prefix_of_expand hlast hn hRun
  rwa [← hfront] at hpre

/-- The frame part of the step: positions `y > x₀ = front.length`. -/
def HypUDhigh : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → UDprop z →
    ∀ (n : Nat), 0 < n → ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (y : Nat) (hy : y + 1 < (OmegaY.Expansion.Dynamics.next z n).val.length) (v : Expr),
        front.length < y →
        v.val = (OmegaY.Expansion.Dynamics.next z n).val.take y ++
          [(OmegaY.Expansion.Dynamics.next z n).val[y] + 1] →
        ∃ m, ¬ Lex (OmegaY.Expansion.Dynamics.next v m) (OmegaY.Expansion.Dynamics.next z n)

theorem hypUDstep_of_high (h : HypUDhigh) : HypUDstep := by
  intro z hzg hzu n hn front last hz hlast y hy v hy1 hv
  have hpre := prefix_of_next z hz hlast hn
  obtain ⟨tail, htail⟩ := hpre
  set u := OmegaY.Expansion.Dynamics.next z n with hu
  rcases lt_trichotomy y front.length with hlt | heq | hgt
  · -- `y < x₀`: `u↑y = z↑y` and `u < z`
    have htake : u.val.take y = z.val.take y := by
      rw [← htail, hz, List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_append_of_le_length (by omega)]
    have hget : u.val[y] = z.val[y]'(by rw [hz]; simp; omega) := by
      simp only [← htail, hz, List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    have hv' : v.val = z.val.take y ++ [z.val[y]'(by rw [hz]; simp; omega) + 1] := by
      rw [hv, htake, hget]
    obtain ⟨m, hm⟩ := hzu y (by rw [hz]; simp; omega) v hy1 hv'
    have hne : z.val ≠ [] := by rw [hz]; simp
    exact ⟨m, fun hl => hm (lex_trans hl (OmegaY.Expansion.Dynamics.next_lex hne n))⟩
  · -- `y = x₀`: `u↑x₀ = z` (Corollary 10.311)
    have hvz : v = z := by
      apply Subtype.ext
      rw [hv, hz]
      have htake : u.val.take y = front := by
        rw [← htail, List.append_assoc, List.take_append_of_le_length (by omega), heq,
          List.take_length]
      have hget : u.val[y] = last - 1 := by
        simp only [← htail, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [heq]
      rw [htake, hget, Nat.sub_add_cancel (by omega)]
    subst hvz
    exact ⟨n, fun hl => lex_asymm hl hl⟩
  · exact h z hzg hzu n hn front last hz hlast y hy v hgt hv

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`, and (UD_mk) for the weak rule. -/
theorem omegaType_eq_weak_of_66pos_UDw (h66 : Hyp66pos) (hUDw : HypUDw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66_UDw (hyp66_of_pos h66) hUDw

/-- **The remaining Lean hypotheses after the induction**: Lemma 10.66 for `m ≥ 1`, and the
frame step of Proposition 10.67. -/
theorem omegaType_eq_weak_of_66pos_step (h66 : Hyp66pos) (hstep : HypUDstep) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_UDw h66 (hypUDw_of_step hstep)

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`, and the positions `y > x₀` of
the frame step of Proposition 10.67. -/
theorem omegaType_eq_weak_of_66pos_high (h66 : Hyp66pos) (hhigh : HypUDhigh) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_step h66 (hypUDstep_of_high hhigh)

#print axioms hypUD_of_UDw
#print axioms hypE_of_66_UD
#print axioms omegaType_eq_weak_of_66_UD
#print axioms omegaType_eq_weak_of_66_UDw
#print axioms omegaType_eq_weak_of_66pos_UDw
#print axioms omegaType_eq_weak_of_66pos_step
#print axioms omegaType_eq_weak_of_66pos_high

end WyPto.Chain
