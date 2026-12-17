import OmegaY.Rows.Lift

/-!
# The lift of a copied row outside its band (notes/11-ss.md, Lemma 10.20 (a))

The copied image of a source row `r` above a marker row `C` with target `κ` has row
`Row.lift C κ r = κ + (-C + r)` (Phyrion1343/WO-PTO-Lean, `EffectiveCopyRead`). When `κ` lies in
the band `[C, bump C e)` and `r` lies at or above the end `bump C e` of that band, the lift is
the identity: this is the case "no ascending root row `C` with `row u ∈ S_C`" of the copy
formula, where `im_i(u) = row u`.
-/

namespace WyPto.Mountain

open OmegaY

theorem lift_eq_self_of_above_band {root t r : Row} {e : Nat}
    (ht : root ≤ t) (htc : t < Row.bump root e) (hr : Row.bump root e ≤ r) :
    Row.lift root t r = r := by
  have hroot_r : root ≤ r := (le_of_lt (Row.lt_bump root e)).trans hr
  have hj : e < Row.jump root r := by
    by_contra h
    exact absurd (Row.lt_cap_of_jump_le (le_of_not_gt h)) (not_lt_of_ge hr)
  have hagree := Row.jump_le_iff.mp (Row.jump_le_of_lt_bump ht htc)
  have hg : Row.gap root r ≠ 0 := by
    intro h0
    have he := Row.add_gap hroot_r
    rw [h0, Row.add_zero] at he
    subst he
    exact absurd hr (not_le_of_gt (Row.lt_bump root e))
  conv_rhs => rw [← Row.add_gap hroot_r]
  apply Row.ext
  intro i
  rw [Row.lift, Row.coeff_add, Row.coeff_add, if_neg hg, if_neg hg, Row.jump_zero_gap hroot_r]
  split_ifs with h1 h2
  · rfl
  · rw [← hagree i (by omega)]
  · rw [← hagree i (by omega)]

#print axioms lift_eq_self_of_above_band

end WyPto.Mountain
