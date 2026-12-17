import WyPto.Total.Skeleton

/-!
# The frames `W_k` and the positions `y > x₀` (notes/17-ud.md §3, proof of Proposition 10.63)

For a weak-generated `z = front ++ [last]` with `last > 1`, `x₀ = |front|` and width `w`, the
frames `W_0 = z, W_1, W_2, …` have length `L_k + 1` with `L_k = x₀ + k w` (from (Rt)), end in a
value `> 1`, and satisfy

* (SS) `W_k[n]_weak = W_{k+1}[n-1]_weak` for `n ≥ 1`;
* (TR⁺), position form: if `W_k` satisfies (UD) at `y ∈ (L_k - w, L_k)`, then `W_{k+1}`
  satisfies (UD) at `y + w`.

From these, `u = z[n]_weak` satisfies (UD) at every `y > x₀`: for `L_k < y < L_{k+1}`,
`u↑y = W_{k+1}↑y` and `u < W_{k+1}`; for `y = L_k`, `u↑L_k = W_k` and `u = W_k[n-k]_weak`.
-/

namespace WyPto.Chain

open WyPto.Dyn
open OmegaY.Expansion.Dynamics (Expr Lex lex_trans lex_asymm lex_trichotomy)

/-- (UD) of `u` at one position `y`. -/
def UDat (u : Expr) (y : Nat) : Prop :=
  ∀ (hy : y + 1 < u.val.length) (v : Expr), v.val = u.val.take y ++ [u.val[y] + 1] →
    ∃ m, ¬ Lex (OmegaY.Expansion.Dynamics.next v m) u

/-- The frames of `z` (17-ud §3.1), with the facts (Rt), (SS), (TR⁺) as fields. -/
structure Frames (z : Expr) where
  W : Nat → Expr
  x0 : Nat
  w : Nat
  W_zero : W 0 = z
  w_pos : 0 < w
  w_le : w ≤ x0
  len : ∀ k, (W k).val.length = x0 + k * w + 1
  last : ∀ k, ∃ f l, (W k).val = f ++ [l] ∧ 1 < l
  SS : ∀ k n, 1 ≤ n →
    OmegaY.Expansion.Dynamics.next (W k) n = OmegaY.Expansion.Dynamics.next (W (k + 1)) (n - 1)
  TR : ∀ k y, x0 + k * w < y + w → y < x0 + k * w → UDat (W k) y → UDat (W (k + 1)) (y + w)

namespace Frames

variable {z : Expr} (F : Frames z)

theorem SS_iter (n : Nat) : ∀ j, j ≤ n →
    OmegaY.Expansion.Dynamics.next z n = OmegaY.Expansion.Dynamics.next (F.W j) (n - j)
  | 0, _ => by rw [F.W_zero]; rfl
  | j + 1, hj => by
    rw [SS_iter n j (by omega), F.SS j (n - j) (by omega)]
    congr 1

theorem UD_W (hz : UDprop z) : ∀ k y, F.x0 + k * F.w < y + F.w → y < F.x0 + k * F.w →
    UDat (F.W k) y
  | 0, y, h1, h2 => by
    rw [F.W_zero]
    intro hy v hv
    simp only [Nat.zero_mul, Nat.add_zero] at h1 h2
    exact hz y hy v (by have := F.w_le; omega) hv
  | k + 1, y, h1, h2 => by
    have hw := F.w_le
    have hsucc : (k + 1) * F.w = k * F.w + F.w := Nat.succ_mul k F.w
    have hge : F.w ≤ y := by omega
    have h := F.TR k (y - F.w) (by omega) (by omega) (UD_W hz k (y - F.w) (by omega) (by omega))
    rwa [Nat.sub_add_cancel hge] at h

end Frames

theorem prefix_agree {f u W : List Nat} {l y : Nat} (hfu : List.IsPrefix f u)
    (hW : W = f ++ [l]) (hy : y < f.length) :
    u.take y = W.take y ∧ u[y]? = W[y]? := by
  obtain ⟨t, rfl⟩ := hfu
  subst hW
  refine ⟨?_, ?_⟩
  · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · rw [List.getElem?_append_left hy, List.getElem?_append_left hy]

/-- `W' = f ++ [l]` with `l > 1`: `f` is a prefix of every `W'[c]_weak`. -/
theorem front_prefix_next (W' : Expr) {f : List Nat} {l : Nat} (hW : W'.val = f ++ [l])
    (hl : 1 < l) (c : Nat) : List.IsPrefix f (OmegaY.Expansion.Dynamics.next W' c).val := by
  rcases Nat.eq_zero_or_pos c with h0 | hc
  · subst h0
    rw [OmegaY.Expansion.Dynamics.next_zero, hW]
    simp
  · exact (List.prefix_append f [l - 1]).trans (prefix_of_next W' hW hl hc)

theorem getElem_eq_of_getElem? {a b : List Nat} {y : Nat} (h : a[y]? = b[y]?)
    (ha : y < a.length) (hb : y < b.length) : a[y] = b[y] := by
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
  exact Option.some.inj h

/-- **Proposition 10.63, positions `y > x₀`**, from the frames. -/
theorem hypUDhigh_of_frames
    (hF : ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → UDprop z →
      ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
        ∃ F : Frames z, F.x0 = front.length) :
    HypUDhigh := by
  intro z hzg hzu n hn front last hz hlast y hy v hyx v_eq
  obtain ⟨F, hx0⟩ := hF z hzg hzu front last hz hlast
  set u := OmegaY.Expansion.Dynamics.next z n with hu
  -- `|u| = L_n`
  have hulen : u.val.length = F.x0 + n * F.w := by
    have h := F.SS_iter n n le_rfl
    rw [Nat.sub_self] at h
    rw [hu, h, OmegaY.Expansion.Dynamics.next_zero, List.length_take, F.len n]
    omega
  rw [← hx0] at hyx
  -- `y - x₀ = q w + r`
  have hdm := Nat.div_add_mod (y - F.x0) F.w
  set q := (y - F.x0) / F.w with hq
  set r := (y - F.x0) % F.w with hr
  have hrw : r < F.w := Nat.mod_lt _ F.w_pos
  have hqw : F.w * q = q * F.w := Nat.mul_comm _ _
  have hqn : q < n := by
    by_contra hcon
    have : n * F.w ≤ q * F.w := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · -- `y = L_q`, `1 ≤ q < n`: `u↑L_q = W_q`, `u = W_q[n-q]_weak`
    obtain ⟨f, l, hWq, hl⟩ := F.last q
    have hflen : f.length = F.x0 + q * F.w := by
      have := F.len q
      rw [hWq] at this
      simp at this
      omega
    have hyf : y = f.length := by omega
    have huq : u = OmegaY.Expansion.Dynamics.next (F.W q) (n - q) := F.SS_iter n q (by omega)
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hdm
        omega
      · exact h0
    have hpre := prefix_of_next (F.W q) hWq hl (show 0 < n - q by omega)
    rw [← huq] at hpre
    obtain ⟨t, ht⟩ := hpre
    have hvW : v = F.W q := by
      apply Subtype.ext
      rw [v_eq, hWq]
      have htake : u.val.take y = f := by
        rw [← ht, List.append_assoc, List.take_append_of_le_length (by omega), hyf,
          List.take_length]
      have hget : u.val[y] = l - 1 := by
        simp only [← ht, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [hyf]
      rw [htake, hget, Nat.sub_add_cancel (by omega)]
    subst hvW
    exact ⟨n - q, by rw [← huq]; exact fun h => lex_asymm h h⟩
  · -- `L_q < y < L_{q+1}`: `u↑y = W_{q+1}↑y` and `u < W_{q+1}`
    have hsucc : (q + 1) * F.w = q * F.w + F.w := Nat.succ_mul q F.w
    have huq : u = OmegaY.Expansion.Dynamics.next (F.W (q + 1)) (n - (q + 1)) :=
      F.SS_iter n (q + 1) (by omega)
    obtain ⟨f, l, hW, hl⟩ := F.last (q + 1)
    have hflen : f.length = F.x0 + (q + 1) * F.w := by
      have := F.len (q + 1)
      rw [hW] at this
      simp at this
      omega
    have hpre := front_prefix_next (F.W (q + 1)) hW hl (n - (q + 1))
    rw [← huq] at hpre
    obtain ⟨htake, hget?⟩ := prefix_agree (y := y) hpre hW (by omega)
    have hWlen : y + 1 < (F.W (q + 1)).val.length := by rw [F.len]; omega
    have hget : u.val[y] = (F.W (q + 1)).val[y] :=
      getElem_eq_of_getElem? hget? (by omega) (by omega)
    have hUD := F.UD_W hzu (q + 1) y (by omega) (by omega)
    obtain ⟨m, hm⟩ := hUD hWlen v (by rw [v_eq, htake, hget])
    have hne : (F.W (q + 1)).val ≠ [] := by rw [hW]; simp
    have hlt : Lex u (F.W (q + 1)) := by
      rw [huq]
      exact OmegaY.Expansion.Dynamics.next_lex hne _
    exact ⟨m, fun h => hm (lex_trans h hlt)⟩

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`, and the frames of 17-ud §3. -/
theorem omegaType_eq_weak_of_66pos_frames (h66 : Hyp66pos)
    (hF : ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → UDprop z →
      ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
        ∃ F : Frames z, F.x0 = front.length) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_high h66 (hypUDhigh_of_frames hF)

/-! ## The concrete frames: `W(v)` from the weak expansion -/

theorem legal_stepW {a : List Nat} (ha : OmegaY.Canonical.Legal a) {L : Nat} (h1 : 1 ≤ L)
    (h2 : L < a.length) : OmegaY.Canonical.Legal (a.take L ++ [a[L] + 1]) := by
  rcases ha with h0 | ⟨rest, hrest, hpos⟩
  · subst h0
    simp at h2
  · subst hrest
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hL' : L' < rest.length := by simp at h2; omega
    refine Or.inr ⟨rest.take L' ++ [rest[L'] + 1], by simp, ?_⟩
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hpos v (List.mem_of_mem_take hv)
    · simp at hv
      omega

/-- `W(v)` at the position `L = x₀(v) + w`: the part of `v[2]_weak` before `L`, then its value
at `L` plus one (17-ud §3.1). -/
noncomputable def stepW (v : Expr) (L : Nat) : Expr :=
  if h : 1 ≤ L ∧ L < (OmegaY.Expansion.Dynamics.next v 2).val.length then
    ⟨(OmegaY.Expansion.Dynamics.next v 2).val.take L ++
        [(OmegaY.Expansion.Dynamics.next v 2).val[L] + 1],
      legal_stepW (OmegaY.Expansion.Dynamics.next v 2).property h.1 h.2⟩
  else v

theorem stepW_val {v : Expr} {L : Nat}
    (h : 1 ≤ L ∧ L < (OmegaY.Expansion.Dynamics.next v 2).val.length) :
    (stepW v L).val = (OmegaY.Expansion.Dynamics.next v 2).val.take L ++
      [(OmegaY.Expansion.Dynamics.next v 2).val[L] + 1] := by
  simp only [stepW, dif_pos h]

theorem stepW_len {v : Expr} {L : Nat}
    (h : 1 ≤ L ∧ L < (OmegaY.Expansion.Dynamics.next v 2).val.length) :
    (stepW v L).val.length = L + 1 := by
  rw [stepW_val h]
  simp
  omega

theorem stepW_last {v : Expr} {L : Nat}
    (h : 1 ≤ L ∧ L < (OmegaY.Expansion.Dynamics.next v 2).val.length) :
    ∃ f l, (stepW v L).val = f ++ [l] ∧ 1 < l := by
  refine ⟨_, _, stepW_val h, ?_⟩
  have hpos : 0 < (OmegaY.Expansion.Dynamics.next v 2).val[L] := by
    rcases (OmegaY.Expansion.Dynamics.next v 2).property with h0 | ⟨rest, hrest, hp⟩
    · have := h.2
      simp [h0] at this
    · have hget : (OmegaY.Expansion.Dynamics.next v 2).val[L] =
          (1 :: rest)[L]'(by rw [← hrest]; exact h.2) := by simp only [hrest]
      rw [hget]
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      simp only [hL', List.getElem_cons_succ]
      exact hp _ (List.getElem_mem _)
  omega

/-- `W_0 = z`, `W_{k+1} = W(W_k)` at the position `L_{k+1} = x₀ + (k+1) w`. -/
noncomputable def Wseq (z : Expr) (x0 w : Nat) : Nat → Expr
  | 0 => z
  | k + 1 => stepW (Wseq z x0 w k) (x0 + (k + 1) * w)

/-- The frames of `z` from three facts about `W_k`: the length of `W_k[2]_weak` (from (Rt):
`w(W_k) = w`), (SS) (Lemma 10.65), and (TR⁺) (Proposition 10.68). -/
noncomputable def Frames.ofWseq (z : Expr) {front : List Nat} {last : Nat}
    (hz : z.val = front ++ [last]) (hlast : 1 < last) (w : Nat) (hw : 0 < w)
    (hwx : w ≤ front.length)
    (hRt : ∀ k, front.length + (k + 1) * w <
      (OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2).val.length)
    (hSS : ∀ k n, 1 ≤ n →
      OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
        OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1))
    (hTR : ∀ k y, front.length + k * w < y + w → y < front.length + k * w →
      UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w)) :
    Frames z where
  W := Wseq z front.length w
  x0 := front.length
  w := w
  W_zero := rfl
  w_pos := hw
  w_le := hwx
  len := by
    intro k
    cases k with
    | zero => simp [Wseq, hz]
    | succ k =>
      have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
      exact stepW_len ⟨by omega, hRt k⟩
  last := by
    intro k
    cases k with
    | zero => exact ⟨front, last, hz, hlast⟩
    | succ k =>
      have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
      exact stepW_last ⟨by omega, hRt k⟩
  SS := hSS
  TR := hTR

/-- **The frame leaves** of Proposition 10.67: for every root-having weak-generated `z` that
satisfies (UD), some width `w` makes (Rt) (length form), (SS) and (TR⁺) hold for `Wseq`. -/
def HypWseq : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∃ w, 0 < w ∧ w ≤ front.length ∧
        (∀ k, front.length + (k + 1) * w <
          (OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2).val.length) ∧
        (∀ k n, 1 ≤ n →
          OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
            OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1)) ∧
        (∀ k y, front.length + k * w < y + w → y < front.length + k * w →
          UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w))

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`, and the frame leaves. -/
theorem omegaType_eq_weak_of_66pos_Wseq (h66 : Hyp66pos) (hW : HypWseq) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType := by
  apply omegaType_eq_weak_of_66pos_frames h66
  intro z hzg hzu front last hz hlast
  obtain ⟨w, hw, hwx, hRt, hSS, hTR⟩ := hW z hzg hzu front last hz hlast
  exact ⟨Frames.ofWseq z hz hlast w hw hwx hRt hSS hTR, rfl⟩

/-! ## (Rt): the root column of `W_k` -/

/-- `|v[2]_weak| = x₀ + 2 (x₀ - c_r)` for `v = front ++ [last]`, `last > 1`. -/
theorem next_two_length (v : Expr) {f : List Nat} {l : Nat} (hv : v.val = f ++ [l]) (hl : 1 < l)
    (prep : OmegaY.Expansion.Preparation f l) :
    (OmegaY.Expansion.Dynamics.next v 2).val.length =
      f.length + 2 * (f.length - prep.root.column) := by
  have hRun := OmegaY.Expansion.Dynamics.next_run v 2
  rw [hv] at hRun
  exact prep.expand_length hl (by omega) hRun

theorem exists_preparation {v : Expr} {f : List Nat} {l : Nat} (hv : v.val = f ++ [l])
    (hl : 1 < l) : Nonempty (OmegaY.Expansion.Preparation f l) := by
  obtain ⟨middle, hfront, hmid⟩ := WyPto.Mountain.front_cons_of_legal (hv ▸ v.property) hl
  subst hfront
  exact OmegaY.Expansion.preparation_total middle l hmid hl

/-- (Rt) in the form used here: the root column of `W_k` is at most `L_k - w`. -/
def RtHolds (z : Expr) (x0 w : Nat) : Prop :=
  ∀ k (f : List Nat) (l : Nat), (Wseq z x0 w k).val = f ++ [l] → 1 < l →
    ∀ prep : OmegaY.Expansion.Preparation f l, prep.root.column + w ≤ f.length

theorem Wseq_shape (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (hlast : 1 < last) {w : Nat} (hw : 0 < w) (hwx : w ≤ front.length)
    (hRt : RtHolds z front.length w) : ∀ k,
      (Wseq z front.length w k).val.length = front.length + k * w + 1 ∧
      ∃ f l, (Wseq z front.length w k).val = f ++ [l] ∧ 1 < l ∧
        front.length + (k + 1) * w <
          (OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2).val.length := by
  have hbound : ∀ k, (Wseq z front.length w k).val.length = front.length + k * w + 1 →
      ∀ f l, (Wseq z front.length w k).val = f ++ [l] → 1 < l →
        front.length + (k + 1) * w <
          (OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2).val.length := by
    intro k hlen f l hW hl
    obtain ⟨prep⟩ := exists_preparation hW hl
    have hflen : f.length = front.length + k * w := by rw [hW] at hlen; simp at hlen; omega
    have hc := hRt k f l hW hl prep
    rw [next_two_length _ hW hl prep]
    have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
    omega
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [Wseq, hz], front, last, hz, hlast, ?_⟩
    exact hbound 0 (by simp [Wseq, hz]) front last hz hlast
  | succ k ih =>
    obtain ⟨hlen, f, l, hW, hl, hb⟩ := ih
    have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
    have hcond : 1 ≤ front.length + (k + 1) * w ∧ front.length + (k + 1) * w <
        (OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2).val.length :=
      ⟨by omega, hb⟩
    have hlen' : (Wseq z front.length w (k + 1)).val.length = front.length + (k + 1) * w + 1 :=
      stepW_len hcond
    obtain ⟨f', l', hW', hl'⟩ := stepW_last hcond
    exact ⟨hlen', f', l', hW', hl', hbound (k + 1) hlen' f' l' hW' hl'⟩

/-- **The frame leaves**, with (Rt) as a statement about root columns. -/
def HypWseqRt : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∃ w, 0 < w ∧ w ≤ front.length ∧ RtHolds z front.length w ∧
        (∀ k n, 1 ≤ n →
          OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
            OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1)) ∧
        (∀ k y, front.length + k * w < y + w → y < front.length + k * w →
          UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w))

theorem hypWseq_of_Rt (h : HypWseqRt) : HypWseq := by
  intro z hzg hzu front last hz hlast
  obtain ⟨w, hw, hwx, hRt, hSS, hTR⟩ := h z hzg hzu front last hz hlast
  refine ⟨w, hw, hwx, fun k => ?_, hSS, hTR⟩
  obtain ⟨_, _, _, _, _, hb⟩ := Wseq_shape z hz hlast hw hwx hRt k
  exact hb

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`; (Rt), (SS), (TR⁺) for `W_k`. -/
theorem omegaType_eq_weak_of_66pos_WseqRt (h66 : Hyp66pos) (hW : HypWseqRt) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_Wseq h66 (hypWseq_of_Rt hW)

/-! ## Official generation from (UD) (17-ud, end of the proof of Proposition 10.67) -/

/-- A sequence with (UD) is official-generated, by the chain argument and Lemma 10.66. -/
theorem official_of_UD (h66 : Hyp66) (u : Expr) (hu : UDprop u) : Generated u := by
  apply generated_of_chain u
  intro p hp v hv hvg
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · subst h0
    exact (pos_of_bump_legal u v hp hv).elim
  · by_cases hlt : p + 1 < u.val.length
    · obtain ⟨m, hm⟩ := hu p hlt v hpos hv
      exact ⟨m, not_lex_chain (h66 v hvg m) hm⟩
    · exact ⟨1, not_lex_chain (h66 v hvg 1) (last_position u v hp (by omega) hv)⟩

/-- **The frame leaves**, for `z` generated by both expansions (as in Proposition 10.67). -/
def HypWseqOff : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∃ w, 0 < w ∧ w ≤ front.length ∧ RtHolds z front.length w ∧
        (∀ k n, 1 ≤ n →
          OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
            OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1)) ∧
        (∀ k y, front.length + k * w < y + w → y < front.length + k * w →
          UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w))

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`; (Rt), (SS), (TR⁺) for the frames
of sequences generated by both expansions. -/
theorem omegaType_eq_weak_of_66pos_WseqOff (h66 : Hyp66pos) (hW : HypWseqOff) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType := by
  apply omegaType_eq_weak_of_66pos_WseqRt h66
  intro z hzg hzu front last hz hlast
  exact hW z hzg (official_of_UD (hyp66_of_pos h66) z hzu) hzu front last hz hlast

/-! ## The width is `x₀ - c_r`, and (Rt) at `k = 0` is automatic -/

/-- (Rt) for `k ≥ 1` only. -/
def RtHoldsPos (z : Expr) (x0 w : Nat) : Prop :=
  ∀ k (f : List Nat) (l : Nat), (Wseq z x0 w (k + 1)).val = f ++ [l] → 1 < l →
    ∀ prep : OmegaY.Expansion.Preparation f l, prep.root.column + w ≤ f.length

/-- The root column of a preparation does not depend on the choice of the preparation. -/
theorem prep_root_column_eq {f : List Nat} {l : Nat} (p q : OmegaY.Expansion.Preparation f l) :
    p.root.column = q.root.column := by
  have hi : p.initial = q.initial := Except.ok.inj (p.initial_build.symm.trans q.initial_build)
  have ht := p.initial_top
  rw [hi, q.initial_top] at ht
  have htop : q.lastTop = p.lastTop := Option.some.inj ht
  have hl := q.top_left
  rw [htop, p.top_left] at hl
  rw [Option.some.inj hl]

/-- (Rt) everywhere from (Rt) at `k ≥ 1`, for the width `w = x₀ - c_r(z)`. -/
theorem rtHolds_of_pos (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last]) (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column) (hpos : RtHoldsPos z front.length w) :
    RtHolds z front.length w := by
  intro k f l hW hl prep
  cases k with
  | zero =>
    have hzf : front ++ [last] = f ++ [l] := hz.symm.trans hW
    obtain ⟨hf, hl'⟩ := List.append_inj' hzf rfl
    subst hf
    simp only [List.cons.injEq, and_true] at hl'
    subst hl'
    rw [prep_root_column_eq prep p0]
    have := p0.root_before_last
    omega
  | succ k => exact hpos k f l hW hl prep

/-- **The frame leaves** with the width fixed to `x₀ - c_r(z)`; (Rt) only for `k ≥ 1`. -/
def HypWseqPos : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p0 : OmegaY.Expansion.Preparation front last),
      let w := front.length - p0.root.column
      RtHoldsPos z front.length w ∧
        (∀ k n, 1 ≤ n →
          OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
            OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1)) ∧
        (∀ k y, front.length + k * w < y + w → y < front.length + k * w →
          UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w))

theorem hypWseqOff_of_pos (h : HypWseqPos) : HypWseqOff := by
  intro z hzg hzo hzu front last hz hlast
  obtain ⟨p0⟩ := exists_preparation hz hlast
  obtain ⟨hRt, hSS, hTR⟩ := h z hzg hzo hzu front last hz hlast p0
  have hroot := p0.root_before_last
  exact ⟨_, by omega, Nat.sub_le _ _, rtHolds_of_pos z hz p0 rfl hRt, hSS, hTR⟩

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`; for the frames of sequences
generated by both expansions, with width `x₀ - c_r`: (Rt) for `k ≥ 1`, (SS), (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_WseqPos (h66 : Hyp66pos) (hW : HypWseqPos) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_WseqOff h66 (hypWseqOff_of_pos hW)

/-! ## (Rt) with equality gives (SS) at `n = 1` -/

/-- (Rt) as in 17-ud §3.1: the root column of `W_{k+1}` is `L_k` (here `L_{k+1} - w`). -/
def RtEq (z : Expr) (x0 w : Nat) : Prop :=
  ∀ k (f : List Nat) (l : Nat), (Wseq z x0 w (k + 1)).val = f ++ [l] → 1 < l →
    ∀ prep : OmegaY.Expansion.Preparation f l, prep.root.column + w = f.length

theorem rtHoldsPos_of_eq {z : Expr} {x0 w : Nat} (h : RtEq z x0 w) : RtHoldsPos z x0 w :=
  fun k f l hW hl prep => (h k f l hW hl prep).le

/-- The exact root column at every `k`, with the width `w = x₀ - c_r(z)`. -/
theorem root_exact (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column) (hEq : RtEq z front.length w) :
    ∀ k (f : List Nat) (l : Nat), (Wseq z front.length w k).val = f ++ [l] → 1 < l →
      ∀ prep : OmegaY.Expansion.Preparation f l, prep.root.column + w = f.length := by
  intro k f l hW hl prep
  cases k with
  | zero =>
    have hzf : front ++ [last] = f ++ [l] := hz.symm.trans hW
    obtain ⟨hf, hl'⟩ := List.append_inj' hzf rfl
    subst hf
    simp only [List.cons.injEq, and_true] at hl'
    subst hl'
    rw [prep_root_column_eq prep p0]
    have := p0.root_before_last
    omega
  | succ k => exact hEq k f l hW hl prep

/-- (SS) at `n = 1`: `W_k[1] = W_{k+1}[0]`, from the exact root columns and `next_prefix`. -/
theorem SS_one (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (hlast : 1 < last) (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column) (hEq : RtEq z front.length w) (k : Nat) :
    OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 1 =
      OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) 0 := by
  have hroot := p0.root_before_last
  have hw0 : 0 < w := by omega
  have hwx : w ≤ front.length := by omega
  have hRt : RtHolds z front.length w :=
    rtHolds_of_pos z hz p0 hw (rtHoldsPos_of_eq hEq)
  obtain ⟨hlen, f, l, hW, hl, hb⟩ := Wseq_shape z hz hlast hw0 hwx hRt k
  obtain ⟨prep⟩ := exists_preparation hW hl
  have hexact := root_exact z hz p0 hw hEq k f l hW hl prep
  have hflen : f.length = front.length + k * w := by
    have := congrArg List.length hW
    simp at this
    omega
  set v := Wseq z front.length w k with hv
  have hRun := OmegaY.Expansion.Dynamics.next_run v 1
  rw [hW] at hRun
  have hlen1 := prep.expand_length hl (by omega) hRun
  have hpre := OmegaY.Expansion.Dynamics.next_prefix v (show 1 ≤ 2 by omega)
  apply Subtype.ext
  rw [OmegaY.Expansion.Dynamics.next_zero]
  have hstep : 1 ≤ front.length + (k + 1) * w ∧
      front.length + (k + 1) * w < (OmegaY.Expansion.Dynamics.next v 2).val.length :=
    ⟨by rw [Nat.succ_mul]; omega, hb⟩
  have hsv : (Wseq z front.length w (k + 1)).val =
      (OmegaY.Expansion.Dynamics.next v 2).val.take (front.length + (k + 1) * w) ++
        [(OmegaY.Expansion.Dynamics.next v 2).val[front.length + (k + 1) * w] + 1] := by
    change (stepW v (front.length + (k + 1) * w)).val = _
    exact stepW_val hstep
  rw [hsv]
  have htk : ((OmegaY.Expansion.Dynamics.next v 2).val.take (front.length + (k + 1) * w)).length
      = front.length + (k + 1) * w := by
    simp
    omega
  rw [List.length_append, htk, List.length_singleton, Nat.add_sub_cancel,
    List.take_append_of_le_length (le_of_eq htk.symm), List.take_of_length_le (le_of_eq htk)]
  have hnum : f.length + 1 * (f.length - prep.root.column) = front.length + (k + 1) * w := by
    rw [Nat.one_mul, Nat.succ_mul]
    omega
  rw [List.prefix_iff_eq_take.mp hpre, hlen1, hnum]

/-- **The frame leaves** with (Rt) as an equality and (SS) for `n ≥ 2`. -/
def HypWseqEq : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p0 : OmegaY.Expansion.Preparation front last),
      let w := front.length - p0.root.column
      RtEq z front.length w ∧
        (∀ k n, 2 ≤ n →
          OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
            OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1)) ∧
        (∀ k y, front.length + k * w < y + w → y < front.length + k * w →
          UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w))

theorem hypWseqPos_of_eq (h : HypWseqEq) : HypWseqPos := by
  intro z hzg hzo hzu front last hz hlast p0
  obtain ⟨hEq, hSS, hTR⟩ := h z hzg hzo hzu front last hz hlast p0
  refine ⟨rtHoldsPos_of_eq hEq, fun k n hn => ?_, hTR⟩
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    exact SS_one z hz hlast p0 rfl hEq k
  · exact hSS k n h2

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`; for the frames of sequences
generated by both expansions, with width `x₀ - c_r`: (Rt) as an equality, (SS) for `n ≥ 2`,
(TR⁺). -/
theorem omegaType_eq_weak_of_66pos_WseqEq (h66 : Hyp66pos) (hW : HypWseqEq) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_WseqPos h66 (hypWseqPos_of_eq hW)

/-! ## (Rt) from (SS) at `n = 2`, by comparing lengths -/

/-- The shape of `W_k`: last value `> 1`, length `L_k + 1`, and root column `L_k - w`. -/
def Shape (z : Expr) (x0 w k : Nat) : Prop :=
  ∃ f l, (Wseq z x0 w k).val = f ++ [l] ∧ 1 < l ∧ f.length = x0 + k * w ∧
    ∀ prep : OmegaY.Expansion.Preparation f l, prep.root.column + w = f.length

theorem shape_zero (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (hlast : 1 < last) (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column) : Shape z front.length w 0 := by
  have hroot := p0.root_before_last
  refine ⟨front, last, hz, hlast, by simp, fun prep => ?_⟩
  rw [prep_root_column_eq prep p0]
  omega

/-- One step: `|W_k[2]| = L_k + 2w` and `|W_{k+1}[1]| = L_{k+1} + w(W_{k+1})`, so (SS) at
`n = 2` gives `w(W_{k+1}) = w`. -/
theorem shape_succ (z : Expr) {x0 w k : Nat} (hw0 : 0 < w) (h : Shape z x0 w k)
    (hSS2 : OmegaY.Expansion.Dynamics.next (Wseq z x0 w k) 2 =
      OmegaY.Expansion.Dynamics.next (Wseq z x0 w (k + 1)) 1) :
    Shape z x0 w (k + 1) := by
  obtain ⟨f, l, hW, hl, hflen, hroot_k⟩ := h
  obtain ⟨prep⟩ := exists_preparation hW hl
  have hrk := hroot_k prep
  have hr0 := prep.root_before_last
  set v := Wseq z x0 w k with hv
  have hRun2 := OmegaY.Expansion.Dynamics.next_run v 2
  rw [hW] at hRun2
  have hlen2 := prep.expand_length hl (by omega) hRun2
  have hstep : 1 ≤ x0 + (k + 1) * w ∧
      x0 + (k + 1) * w < (OmegaY.Expansion.Dynamics.next v 2).val.length := by
    rw [hlen2, Nat.succ_mul]
    omega
  obtain ⟨f', l', hW', hl'⟩ := stepW_last hstep
  have hsv := stepW_val hstep
  have hW1 : (Wseq z x0 w (k + 1)).val = f' ++ [l'] := hW'
  have hf'len : f'.length = x0 + (k + 1) * w := by
    have := congrArg List.length (hsv.symm.trans hW')
    simp at this
    omega
  refine ⟨f', l', hW1, hl', hf'len, fun prep' => ?_⟩
  have hRun1 := OmegaY.Expansion.Dynamics.next_run (Wseq z x0 w (k + 1)) 1
  rw [hW1] at hRun1
  have hlen1 := prep'.expand_length hl' (by omega) hRun1
  have heq : (OmegaY.Expansion.Dynamics.next v 2).val.length =
      (OmegaY.Expansion.Dynamics.next (Wseq z x0 w (k + 1)) 1).val.length := by
    rw [hSS2]
  rw [hlen2, hlen1] at heq
  have hr' := prep'.root_before_last
  rw [Nat.succ_mul] at hf'len
  omega

/-- (SS) at `n = 2` for every `k` gives the exact root columns. -/
theorem shape_of_SS2 (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (hlast : 1 < last) (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column)
    (hSS2 : ∀ k, OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2 =
      OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) 1) :
    ∀ k, Shape z front.length w k := by
  have hroot := p0.root_before_last
  intro k
  induction k with
  | zero => exact shape_zero z hz hlast p0 hw
  | succ k ih => exact shape_succ z (by omega) ih (hSS2 k)

theorem rtEq_of_SS2 (z : Expr) {front : List Nat} {last : Nat} (hz : z.val = front ++ [last])
    (hlast : 1 < last) (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column)
    (hSS2 : ∀ k, OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) 2 =
      OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) 1) :
    RtEq z front.length w := by
  intro k f l hW hl prep
  obtain ⟨f0, l0, hW0, _, _, hr⟩ := shape_of_SS2 z hz hlast p0 hw hSS2 (k + 1)
  obtain ⟨hf, hl0⟩ := List.append_inj' (hW.symm.trans hW0) rfl
  subst hf
  simp only [List.cons.injEq, and_true] at hl0
  subst hl0
  exact hr prep

/-- **The frame leaves**: (SS) for `n ≥ 2` and (TR⁺), with the width `w = x₀ - c_r(z)`.
(Rt) and (SS) at `n = 1` follow. -/
def HypWseqSS : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p0 : OmegaY.Expansion.Preparation front last),
      let w := front.length - p0.root.column
      (∀ k n, 2 ≤ n →
          OmegaY.Expansion.Dynamics.next (Wseq z front.length w k) n =
            OmegaY.Expansion.Dynamics.next (Wseq z front.length w (k + 1)) (n - 1)) ∧
        (∀ k y, front.length + k * w < y + w → y < front.length + k * w →
          UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w))

theorem hypWseqEq_of_SS (h : HypWseqSS) : HypWseqEq := by
  intro z hzg hzo hzu front last hz hlast p0
  obtain ⟨hSS, hTR⟩ := h z hzg hzo hzu front last hz hlast p0
  exact ⟨rtEq_of_SS2 z hz hlast p0 rfl (fun k => hSS k 2 le_rfl), hSS, hTR⟩

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`; for the frames of sequences
generated by both expansions, with width `x₀ - c_r`: (SS) for `n ≥ 2` and (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_WseqSS (h66 : Hyp66pos) (hW : HypWseqSS) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_WseqEq h66 (hypWseqEq_of_SS hW)

/-! ## (SS) in a general form -/

/-- **(SS) for every legal sequence with a root** (Lemma 10.65 without the frames): with
`x₀ = |f|`, `w = x₀ - c_r(s)` and `W(s) = s[2]|_{x₀+w} ⌢ (s[2]_{x₀+w} + 1)`,
`s[n] = W(s)[n-1]` for `n ≥ 2`. `#eval` of the Lean expansion finds no counterexample among the
legal sequences of length `≤ 6` with small values (41-lean §6). -/
def HypSSgen : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → 1 < l →
    ∀ (prep : OmegaY.Expansion.Preparation f l) (n : Nat), 2 ≤ n →
      OmegaY.Expansion.Dynamics.next s n =
        OmegaY.Expansion.Dynamics.next
          (stepW s (f.length + (f.length - prep.root.column))) (n - 1)

theorem SS_of_shape (hgen : HypSSgen) (z : Expr) {x0 w k : Nat} (h : Shape z x0 w k) :
    ∀ n, 2 ≤ n → OmegaY.Expansion.Dynamics.next (Wseq z x0 w k) n =
      OmegaY.Expansion.Dynamics.next (Wseq z x0 w (k + 1)) (n - 1) := by
  intro n hn
  obtain ⟨f, l, hW, hl, hflen, hroot⟩ := h
  obtain ⟨prep⟩ := exists_preparation hW hl
  have hr := hroot prep
  have hidx : f.length + (f.length - prep.root.column) = x0 + (k + 1) * w := by
    rw [Nat.succ_mul]
    omega
  have := hgen (Wseq z x0 w k) f l hW hl prep n hn
  rw [hidx] at this
  exact this

theorem shape_of_gen (hgen : HypSSgen) (z : Expr) {front : List Nat} {last : Nat}
    (hz : z.val = front ++ [last]) (hlast : 1 < last)
    (p0 : OmegaY.Expansion.Preparation front last) {w : Nat}
    (hw : w = front.length - p0.root.column) : ∀ k, Shape z front.length w k := by
  have hroot := p0.root_before_last
  intro k
  induction k with
  | zero => exact shape_zero z hz hlast p0 hw
  | succ k ih => exact shape_succ z (by omega) ih (SS_of_shape hgen z ih 2 le_rfl)

/-- **(TR⁺) for the frames** (Proposition 10.68), with the width `w = x₀ - c_r(z)`. -/
def HypTRw : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p0 : OmegaY.Expansion.Preparation front last),
      let w := front.length - p0.root.column
      ∀ k y, front.length + k * w < y + w → y < front.length + k * w →
        UDat (Wseq z front.length w k) y → UDat (Wseq z front.length w (k + 1)) (y + w)

theorem hypWseqSS_of_gen (hgen : HypSSgen) (htr : HypTRw) : HypWseqSS := by
  intro z hzg hzo hzu front last hz hlast p0
  exact ⟨fun k n hn => SS_of_shape hgen z (shape_of_gen hgen z hz hlast p0 rfl k) n hn,
    htr z hzg hzo hzu front last hz hlast p0⟩

/-- **The remaining Lean hypotheses**: Lemma 10.66 for `m ≥ 1`; (SS) for every legal sequence
with a root; (TR⁺) for the frames of sequences generated by both expansions. -/
theorem omegaType_eq_weak_of_66pos_SSgen_TR (h66 : Hyp66pos) (hgen : HypSSgen)
    (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_WseqSS h66 (hypWseqSS_of_gen hgen htr)

#print axioms hypUDhigh_of_frames
#print axioms omegaType_eq_weak_of_66pos_frames
#print axioms omegaType_eq_weak_of_66pos_Wseq
#print axioms omegaType_eq_weak_of_66pos_WseqRt
#print axioms omegaType_eq_weak_of_66pos_WseqOff
#print axioms omegaType_eq_weak_of_66pos_WseqPos
#print axioms omegaType_eq_weak_of_66pos_WseqEq
#print axioms omegaType_eq_weak_of_66pos_WseqSS
#print axioms omegaType_eq_weak_of_66pos_SSgen_TR

end WyPto.Chain
