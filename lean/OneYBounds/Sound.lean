import OneYBounds.SoundForm

/-!
# Soundness of the checker inside a model

In a model `M` of `Z2` with sets `S` satisfying the supply sentence, an
accepted certificate for a step `(d, d')` carries every representation of `d`
to a representation of `d'` whose last label is smaller (`sound`,
docs/task.md 1-3-4-3-1).

The proof is an induction on the lines with the invariant `SoundForm.Q`: a
labelling `E` of term codes under which the facts of the lines read so far are
true. A line of finite reflection whose witness terms `E` does not label yet
extends `E` by the witnesses that (S3) gives.
-/

namespace OneYBounds.Sound

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply SoundForm
open Z2BM4.DiagramColumns (Num Real below member pair succ)

variable {M : Structure.{0,0,0,0} sig}

/-! ## Monotonicity in the labelling -/

section Mono

variable {S : Data M} {E E' : Real M} (h : ∀ x, member x E → member x E')
include h

theorem trueE_mono {ψ : Num M} : TrueE S E ψ → TrueE S E' ψ := by
  rintro (⟨a, b, rfl, va, vb, h1, h2, h3⟩ | ⟨k, a, b, c, rfl, va, vb, vc, h1, h2, h3, h4⟩)
  · exact .inl ⟨a, b, rfl, va, vb, h _ h1, h _ h2, h3⟩
  · exact .inr ⟨k, a, b, c, rfl, va, vb, vc, h _ h1, h _ h2, h _ h3, h4⟩

theorem conclHold_mono {I : Num M} : ConclHold S E I → ConclHold S E' I := by
  rintro ⟨size, al, cut, K, θ, β, fl, nl, hI, hc⟩
  exact ⟨size, al, cut, K, θ, β, fl, nl, hI, fun φ hφ => trueE_mono h (hc φ hφ)⟩

theorem lines_mono {L m n : Num M} : Lines S E L m n → Lines S E' L m n := by
  intro hl j hj hjn
  obtain ⟨y, hy, ht⟩ := hl j hj hjn
  exact ⟨y, hy, fun ψ hψ => trueE_mono h (ht ψ hψ)⟩

theorem base_mono {G : Real M} {size : Num M} : Base G size E → Base G size E' := by
  intro hb i hi
  obtain ⟨v, h1, h2⟩ := hb i hi
  exact ⟨v, h1, h _ h2⟩

end Mono

variable (hM : Theory.Models M Z2)
include hM

/-! ## Pairs, tags and facts -/

section Basic

theorem pinj {a b c d : Num M} (h : pair a b = pair c d) : a = c ∧ b = d :=
  Z2BM4.DiagramPairing.injective hM h

theorem numV_inj : {i j : Nat} → numV (M := M) i = numV j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (Model.succ_ne_zero hM _)
  | _ + 1, 0, h => absurd h (Model.succ_ne_zero hM _)
  | _ + 1, _ + 1, h => congrArg (· + 1) (numV_inj (Model.succ_inj hM h))

theorem tag_ne {i j : Nat} (hij : i ≠ j) {a b : Num M} : pair (numV i) a ≠ pair (numV j) b :=
  fun h => hij (numV_inj hM (pinj hM h).1)

theorem below_of_le_below {r p q : Num M} (h1 : below r (succ p)) (h2 : below p q) :
    below r q := by
  rcases (Z2BM4.DiagramColumns.below_succ hM r p).mp h1 with h | rfl
  · exact Z2BM4.DiagramPairing.below_trans hM h h2
  · exact h2

variable {S : Data M}

theorem trueE_lt {E : Real M} {a b : Num M} :
    TrueE S E (ltV a b) ↔ ∃ va vb, Val E a va ∧ Val E b vb ∧ S.Lt va vb := by
  constructor
  · rintro (⟨a', b', h, hv⟩ | ⟨k, a', b', c', h, -⟩)
    · obtain ⟨-, h2⟩ := pinj hM h
      obtain ⟨rfl, rfl⟩ := pinj hM h2
      exact hv
    · exact absurd h (tag_ne hM (by decide))
  · intro h; exact .inl ⟨a, b, rfl, h⟩

theorem trueE_rel {E : Real M} {k a b c : Num M} :
    TrueE S E (relV k a b c) ↔
      ∃ va vb vc, Val E a va ∧ Val E b vb ∧ Val E c vc ∧ S.R k va vb vc := by
  constructor
  · rintro (⟨a', b', h, -⟩ | ⟨k', a', b', c', h, hv⟩)
    · exact absurd h (tag_ne hM (by decide))
    · obtain ⟨-, h2⟩ := pinj hM h
      obtain ⟨rfl, h3⟩ := pinj hM h2
      obtain ⟨rfl, h4⟩ := pinj hM h3
      obtain ⟨rfl, rfl⟩ := pinj hM h4
      exact hv
  · intro h; exact .inr ⟨k, a, b, c, rfl, h⟩

theorem factOf_hyp {φ ψ : Num M} (h : FactOf (pair (numV 1) φ) ψ) : ψ = φ := by
  rcases h with ⟨φ', h1, rfl⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · exact (pinj hM h1).2.symm
  all_goals exact absurd h1 (tag_ne hM (by decide))

theorem factOf_trans {a b c ψ : Num M} (h : FactOf (pair (numV 2) (pair a (pair b c))) ψ) :
    ψ = ltV a c := by
  rcases h with ⟨_, h1, -⟩ | ⟨a', b', c', h1, rfl⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · exact absurd h1 (tag_ne hM (by decide))
  · obtain ⟨-, h2⟩ := pinj hM h1
    obtain ⟨rfl, h3⟩ := pinj hM h2
    obtain ⟨-, rfl⟩ := pinj hM h3
    rfl
  all_goals exact absurd h1 (tag_ne hM (by decide))

theorem factOf_strict {k i a b ψ : Num M}
    (h : FactOf (pair (numV 3) (pair k (pair i (pair a b)))) ψ) : ψ = ltV a b := by
  rcases h with ⟨_, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨k', i', a', b', h1, rfl⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · exact absurd h1 (tag_ne hM (by decide))
  · exact absurd h1 (tag_ne hM (by decide))
  · obtain ⟨-, h2⟩ := pinj hM h1
    obtain ⟨-, h3⟩ := pinj hM h2
    obtain ⟨-, h4⟩ := pinj hM h3
    obtain ⟨rfl, rfl⟩ := pinj hM h4
    rfl
  all_goals exact absurd h1 (tag_ne hM (by decide))

theorem factOf_weak {k s l p c ψ : Num M}
    (h : FactOf (pair (numV 4) (pair k (pair s (pair l (pair p c))))) ψ) :
    ψ = relV k s p c := by
  rcases h with ⟨_, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨k', s', l', p', c', h1, rfl⟩ | ⟨_, _, h1, -⟩
  · exact absurd h1 (tag_ne hM (by decide))
  · exact absurd h1 (tag_ne hM (by decide))
  · exact absurd h1 (tag_ne hM (by decide))
  · obtain ⟨-, h2⟩ := pinj hM h1
    obtain ⟨rfl, h3⟩ := pinj hM h2
    obtain ⟨rfl, h4⟩ := pinj hM h3
    obtain ⟨-, h5⟩ := pinj hM h4
    obtain ⟨rfl, rfl⟩ := pinj hM h5
    rfl
  · exact absurd h1 (tag_ne hM (by decide))

theorem factOf_reflect {I φ ψ : Num M} (h : FactOf (pair (numV 5) (pair I φ)) ψ) : ψ = φ := by
  rcases h with ⟨_, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨I', φ', h1, rfl⟩
  · exact absurd h1 (tag_ne hM (by decide))
  · exact absurd h1 (tag_ne hM (by decide))
  · exact absurd h1 (tag_ne hM (by decide))
  · exact absurd h1 (tag_ne hM (by decide))
  · exact ((pinj hM (pinj hM h1).2).2).symm

theorem witV_inj {I i I' i' : Num M} (h : witV I i = witV I' i') : I = I' ∧ i = i' :=
  pinj hM (pinj hM h).2

theorem dec8_inj {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : Num M}
    (h : pair a1 (pair a2 (pair a3 (pair a4 (pair a5 (pair a6 (pair a7 a8)))))) =
      pair b1 (pair b2 (pair b3 (pair b4 (pair b5 (pair b6 (pair b7 b8))))))) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 := by
  obtain ⟨h1, e1⟩ := pinj hM h
  obtain ⟨h2, e2⟩ := pinj hM e1
  obtain ⟨h3, e3⟩ := pinj hM e2
  obtain ⟨h4, e4⟩ := pinj hM e3
  obtain ⟨h5, e5⟩ := pinj hM e4
  obtain ⟨h6, e6⟩ := pinj hM e5
  obtain ⟨h7, h8⟩ := pinj hM e6
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- A fact known at line `m` of a list whose facts below `m` are true is true. -/
theorem known_true {E : Real M} {L m n ψ : Num M} (hl : Lines S E L m n)
    (hmn : ∀ j, below j m → below j n) (hk : Known L m ψ) : TrueE S E ψ := by
  obtain ⟨j, hj, y, hy, hf⟩ := hk
  obtain ⟨y', hy', ht⟩ := hl j hj (hmn j hj)
  rw [at_unique hM hy hy'] at hf
  exact ht ψ hf

theorem conclHold_apply {E : Real M} {I φ size al cut K θ β fl nl : Num M}
    (hc : ConclHold S E I)
    (hI : I = pair size (pair al (pair cut (pair K (pair θ (pair β (pair fl nl)))))))
    (hφ : Concl I φ size al cut fl nl) : TrueE S E φ := by
  obtain ⟨size', al', cut', K', θ', β', fl', nl', hI', hc⟩ := hc
  obtain ⟨rfl, rfl, rfl, -, -, -, rfl, rfl⟩ := dec8_inj hM (hI.symm.trans hI')
  exact hc φ hφ

theorem lines_succ {E : Real M} {L m n y : Num M} (hl : Lines S E L m n) (hy : At L m y)
    (ht : ∀ ψ, FactOf y ψ → TrueE S E ψ) : Lines S E L (succ m) n := by
  intro j hj hjn
  rcases (Z2BM4.DiagramColumns.below_succ hM j m).mp hj with hj | rfl
  · exact hl j hj hjn
  · exact ⟨y, hy, ht⟩

theorem lines_succ_of_not {E : Real M} {L m n : Num M} (hl : Lines S E L m n)
    (hm : ¬ below m n) : Lines S E L (succ m) n := by
  intro j hj hjn
  rcases (Z2BM4.DiagramColumns.below_succ hM j m).mp hj with hj | rfl
  · exact hl j hj hjn
  · exact absurd hjn hm

end Basic

/-! ## Representations and side conditions -/

section RepFacts

variable {S : Data M} {size al : Num M} {F : Real M}

omit hM in
theorem rep_func (h : Rep S (pair size al) F) : Supply.Func F := by
  obtain ⟨_, _, _, hF, -⟩ := h
  exact hF

theorem rep_total (h : Rep S (pair size al) F) : ∀ i, below i size → ∃ v, Val F i v ∧ S.InA v := by
  obtain ⟨s, a, e, -, ht, -⟩ := h
  obtain ⟨rfl, rfl⟩ := pinj hM e
  exact ht

theorem rep_lt (h : Rep S (pair size al) F) {i j a b : Num M} (hj : below j size)
    (hij : below i j) (ha : Val F i a) (hb : Val F j b) : S.Lt a b := by
  obtain ⟨s, al', e, hF, -, ho, -⟩ := h
  obtain ⟨rfl, rfl⟩ := pinj hM e
  obtain ⟨a', b', ha', hb', hlt⟩ := ho j hj i hij
  rw [hF _ _ _ ha ha', hF _ _ _ hb hb']
  exact hlt

theorem rep_atom (h : Rep S (pair size al) F) {n idx l r p c a b cc : Num M} (hn : Len al n)
    (hidx : below idx n) (he : At al idx (pair l (pair r (pair p c)))) (ha : Val F r a)
    (hb : Val F p b) (hc : Val F c cc) : S.R l a b cc := by
  obtain ⟨s, al', e, hF, -, -, n', hn', hat⟩ := h
  obtain ⟨rfl, rfl⟩ := pinj hM e
  obtain rfl := len_unique hM hn hn'
  obtain ⟨e', he', l', r', p', c', ee, a', b', cc', ha', hb', hc', hR⟩ := hat idx hidx
  rw [at_unique hM he' he] at ee
  obtain ⟨rfl, e1⟩ := pinj hM ee
  obtain ⟨rfl, e2⟩ := pinj hM e1
  obtain ⟨rfl, rfl⟩ := pinj hM e2
  rw [hF _ _ _ ha ha', hF _ _ _ hb hb', hF _ _ _ hc hc']
  exact hR

end RepFacts

theorem side_atom {size al cut K fl nl n idx l r p c : Num M} (hs : Side size al cut K fl nl)
    (hn : Len al n) (hidx : below idx n) (he : At al idx (pair l (pair r (pair p c)))) :
    below r (succ p) ∧ below p c ∧ below c size := by
  obtain ⟨-, -, -, ⟨n', hn', hav⟩, -⟩ := hs
  obtain rfl := len_unique hM hn hn'
  obtain ⟨e', he', l', r', p', c', ee, h1, h2, h3⟩ := hav idx hidx
  rw [at_unique hM he' he] at ee
  obtain ⟨-, e1⟩ := pinj hM ee
  obtain ⟨rfl, e2⟩ := pinj hM e1
  obtain ⟨rfl, rfl⟩ := pinj hM e2
  exact ⟨h1, h2, h3⟩

theorem side_need {size al cut K fl nl n idx l r p : Num M} (hs : Side size al cut K fl nl)
    (hn : Len nl n) (hidx : below idx n) (hd : At nl idx (pair l (pair r p))) :
    below r (succ p) ∧ below p size := by
  obtain ⟨-, -, -, -, n', hn', hnv⟩ := hs
  obtain rfl := len_unique hM hn hn'
  obtain ⟨d', hd', l', r', p', dd, h1, h2, -⟩ := hnv idx hidx
  rw [at_unique hM hd' hd] at dd
  obtain ⟨-, e1⟩ := pinj hM dd
  obtain ⟨rfl, rfl⟩ := pinj hM e1
  exact ⟨h1, h2⟩

/-! ## The lines other than finite reflection -/

section Lines

variable {S : Data M} {bd : Num M} (hS : Supply.Holds S bd)

/-- A hypothesis of a represented diagram is true. -/
theorem hyp_true {G E : Real M} {size al φ : Num M} (hRep : Rep S (pair size al) G)
    (hbase : Base G size E) (hφ : Start (pair size al) φ) : TrueE S E φ := by
  obtain ⟨s1, a1, e1, hG, -, hord, hrel⟩ := hRep
  obtain ⟨rfl, rfl⟩ := pinj hM e1
  obtain ⟨s2, a2, e2, h⟩ := hφ
  obtain ⟨rfl, rfl⟩ := pinj hM e2
  rcases h with ⟨a, b, rfl, j, hj, i, hij, rfl, rfl⟩ |
    ⟨l, a, b, c, rfl, n, hn, idx, hidx, e, he, l', r, p, ch, rfl, hrp, hpc, hc, rfl, rfl, rfl, rfl⟩
  · obtain ⟨va, vb, hva, hvb, hlt⟩ := hord j hj i hij
    obtain ⟨va', hga, hea⟩ := hbase i (Z2BM4.DiagramPairing.below_trans hM hij hj)
    obtain ⟨vb', hgb, heb⟩ := hbase j hj
    rw [hG _ _ _ hga hva] at hea
    rw [hG _ _ _ hgb hvb] at heb
    exact (trueE_lt hM).mpr ⟨va, vb, hea, heb, hlt⟩
  · obtain ⟨n', hn', hrel⟩ := hrel
    obtain rfl := len_unique hM hn' hn
    obtain ⟨e', he', l2, r2, p2, c2, e2, va, vb, vc, h1, h2, h3, hR⟩ := hrel idx hidx
    rw [at_unique hM he' he] at e2
    obtain ⟨rfl, e3⟩ := pinj hM e2
    obtain ⟨rfl, e4⟩ := pinj hM e3
    obtain ⟨rfl, rfl⟩ := pinj hM e4
    have hp : below p size := Z2BM4.DiagramPairing.below_trans hM hpc hc
    have hr : below r size := below_of_le_below hM hrp hp
    obtain ⟨va', hga, hea⟩ := hbase r hr
    obtain ⟨vb', hgb, heb⟩ := hbase p hp
    obtain ⟨vc', hgc, hec⟩ := hbase ch hc
    rw [hG _ _ _ hga h1] at hea
    rw [hG _ _ _ hgb h2] at heb
    rw [hG _ _ _ hgc h3] at hec
    exact (trueE_rel hM).mpr ⟨va, vb, vc, hea, heb, hec, hR⟩

include hS

/-- A line of finite reflection: either `E` labels the witnesses of the instance
already, or (S3) gives witnesses and `E` is extended by them. -/
theorem reflect_step {E : Real M} (hE : Supply.Func E) (hD : Dom S E) (hF : Fresh S E)
    {L m : Num M} (kt : ∀ ψ, Known L m ψ → TrueE S E ψ) {I size al cut K θ β fl nl : Num M}
    (hI : I = pair size (pair al (pair cut (pair K (pair θ (pair β (pair fl nl)))))))
    (hside : Side size al cut K fl nl) (hprem : Prem L m size al cut K θ β fl nl) :
    ∃ E', (∀ y, member y E → member y E') ∧ Supply.Func E' ∧ Dom S E' ∧ Fresh S E' ∧
      ConclHold S E' I := by
  by_cases hfr : ∃ i v, Val E (witV I i) v
  · obtain ⟨i, v, hv⟩ := hfr
    exact ⟨E, fun _ h => h, hE, hD, hF, hF I i v hv⟩
  have hnew : ∀ i v, ¬ Val E (witV I i) v := fun i v h => hfr ⟨i, v, h⟩
  obtain ⟨hpo, ⟨na, hna, hpa⟩, hpb, ⟨a0, ha0, hk0⟩, ⟨n5, hn5, hp5⟩, ⟨n6, hn6, hp6⟩⟩ := hprem
  obtain ⟨vθ, va0, vβ, hθ, hva0, hβ, hR0⟩ := (trueE_rel hM).mp (kt _ hk0)
  -- the function `F = E ∘ fl`
  obtain ⟨Fs, hFs⟩ := Arith.setOf hM (compSetF 0 (.var 1))
    (push fl (fun _ => Z2BM4.DiagramColumns.zero M)) (fun _ => E)
    (fun x => ∃ i v, x = pair i v ∧ ∃ t, At fl i t ∧ Val E t v)
    (fun _ => holds_compSetF hM 0 (.var 1))
  have valF : ∀ i v, Val Fs i v ↔ ∃ t, At fl i t ∧ Val E t v := by
    intro i v
    refine (hFs _).trans ⟨?_, fun h => ⟨i, v, rfl, h⟩⟩
    rintro ⟨i', v', e, h⟩
    obtain ⟨rfl, rfl⟩ := pinj hM e
    exact h
  have funcF : Supply.Func Fs := by
    intro i v w hv hw
    obtain ⟨t, ht, hv⟩ := (valF i v).mp hv
    obtain ⟨t', ht', hw⟩ := (valF i w).mp hw
    rw [at_unique hM ht ht'] at hv
    exact hE _ _ _ hv hw
  have hbelowβ : ∀ i, below i size → ∃ v, Val Fs i v ∧ S.Lt v vβ := by
    intro i hi
    obtain ⟨a, ha, hk⟩ := hpb i hi
    obtain ⟨va, vb, h1, h2, h3⟩ := (trueE_lt hM).mp (kt _ hk)
    rw [hE _ _ _ h2 hβ] at h3
    exact ⟨va, (valF i va).mpr ⟨a, ha, h1⟩, h3⟩
  have hrep : Rep S (pair size al) Fs := by
    refine ⟨size, al, rfl, funcF, fun i hi => ?_, fun j hj i hij => ?_, na, hna, fun idx hidx => ?_⟩
    · obtain ⟨v, hv, -⟩ := hbelowβ i hi
      obtain ⟨t, -, ht⟩ := (valF i v).mp hv
      exact ⟨v, hv, hD _ _ ht⟩
    · obtain ⟨a, ha, b, hb, hk⟩ := hpo j hj i hij
      obtain ⟨va, vb, h1, h2, h3⟩ := (trueE_lt hM).mp (kt _ hk)
      exact ⟨va, vb, (valF i va).mpr ⟨a, ha, h1⟩, (valF j vb).mpr ⟨b, hb, h2⟩, h3⟩
    · obtain ⟨e, he, l, r, p, c, rfl, fr, hfr, fp, hfp, fc, hfc, hk⟩ := hpa idx hidx
      obtain ⟨vr, vp, vc, h1, h2, h3, hR⟩ := (trueE_rel hM).mp (kt _ hk)
      exact ⟨_, he, l, r, p, c, rfl, vr, vp, vc, (valF r vr).mpr ⟨fr, hfr, h1⟩,
        (valF p vp).mpr ⟨fp, hfp, h2⟩, (valF c vc).mpr ⟨fc, hfc, h3⟩, hR⟩
  have hneeds : ∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p,
      d = pair l (pair r p) ∧ (l = K → ∃ a, Val Fs r a ∧ S.Lt a vθ) ∧
        ∃ fr fp, Val Fs r fr ∧ Val Fs p fp ∧ S.R l fr fp vβ := by
    refine ⟨n6, hn6, fun idx hidx => ?_⟩
    obtain ⟨d, hd, l, r, p, rfl, fr, hfr, fp, hfp, hk⟩ := hp6 idx hidx
    obtain ⟨vr, vp, vb, h1, h2, h3, hR⟩ := (trueE_rel hM).mp (kt _ hk)
    rw [hE _ _ _ h3 hβ] at hR
    refine ⟨_, hd, l, r, p, rfl, fun hl => ?_, vr, vp, (valF r vr).mpr ⟨fr, hfr, h1⟩,
      (valF p vp).mpr ⟨fp, hfp, h2⟩, hR⟩
    obtain rfl := len_unique hM hn5 hn6
    obtain ⟨d', hd', l', r', p', e', h5⟩ := hp5 idx hidx
    rw [at_unique hM hd' hd] at e'
    obtain ⟨rfl, e2⟩ := pinj hM e'
    obtain ⟨rfl, -⟩ := pinj hM e2
    obtain ⟨a, ha, hk'⟩ := h5 hl
    obtain ⟨va, vt, h6, h7, h8⟩ := (trueE_lt hM).mp (kt _ hk')
    rw [hE _ _ _ h7 hθ] at h8
    exact ⟨va, (valF r va).mpr ⟨a, ha, h6⟩, h8⟩
  -- (S3)
  obtain ⟨W, hWrep, hWF, t, hFt, hWt, hWn⟩ :=
    hS.reflect size al cut K nl vθ vβ Fs ⟨hside.1, hside.2.2.2.1, hside.2.2.2.2⟩ hrep
      (hD _ _ hβ) hbelowβ ⟨va0, (valF cut va0).mpr ⟨a0, ha0, hva0⟩, hR0⟩ hneeds
  -- the extension `E'`
  obtain ⟨E', hE'⟩ := Arith.setOf hM (extSetF 0 1 (.var 1) (.var 2) (.var 3))
    (push I (push cut (push size (fun _ => Z2BM4.DiagramColumns.zero M)))) (push E (fun _ => W))
    (fun x => member x E ∨ ∃ i w, x = pair (witV I i) w ∧ ¬ below i cut ∧ below i size ∧ Val W i w)
    (fun _ => holds_extSetF 0 1 (.var 1) (.var 2) (.var 3))
  have valE' : ∀ k v, Val E' k v ↔
      Val E k v ∨ ∃ i, k = witV I i ∧ ¬ below i cut ∧ below i size ∧ Val W i v := by
    intro k v
    refine (hE' _).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨i, w, e, h⟩
      obtain ⟨rfl, rfl⟩ := pinj hM e
      exact ⟨i, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact ⟨i, v, rfl, h⟩
  have sub : ∀ y, member y E → member y E' := fun y h => (hE' y).mpr (.inl h)
  have funcE' : Supply.Func E' := by
    intro k v w hv hw
    rcases (valE' k v).mp hv with hv | ⟨i, rfl, -, -, hv⟩ <;>
      rcases (valE' _ w).mp hw with hw | ⟨i', e, -, -, hw⟩
    · exact hE _ _ _ hv hw
    · subst e; exact absurd hv (hnew _ _)
    · exact absurd hw (hnew _ _)
    · obtain ⟨-, rfl⟩ := witV_inj hM e
      exact rep_func hWrep _ _ _ hv hw
  have domE' : Dom S E' := by
    intro k v hv
    rcases (valE' k v).mp hv with hv | ⟨i, -, -, hi, hv⟩
    · exact hD _ _ hv
    · obtain ⟨w, hw, hA⟩ := rep_total hM hWrep i hi
      rw [rep_func hWrep _ _ _ hv hw]
      exact hA
  have witval : ∀ i a, below i size → Wit I cut fl i a → ∃ w, Val W i w ∧ Val E' a w := by
    intro i a hi hw
    rcases hw with ⟨hic, ha⟩ | ⟨hic, rfl⟩
    · obtain ⟨v, hv, -⟩ := hbelowβ i hi
      obtain ⟨t', ht', hvt⟩ := (valF i v).mp hv
      rw [at_unique hM ha ht']
      exact ⟨v, hWF i hic v hv, sub _ hvt⟩
    · obtain ⟨w, hw, -⟩ := rep_total hM hWrep i hi
      exact ⟨w, hw, (valE' _ w).mpr (.inr ⟨i, rfl, hic, hi, hw⟩)⟩
  have topval : ∀ tc, At fl cut tc → Val E' tc t := by
    intro tc htc
    obtain ⟨t', ht', hv⟩ := (valF cut t).mp hFt
    rw [at_unique hM htc ht']
    exact sub _ hv
  have concl : ConclHold S E' I := by
    refine ⟨size, al, cut, K, θ, β, fl, nl, hI, fun φ hφ => ?_⟩
    rcases hφ with ⟨a, b, rfl, j, hj, i, hij, hwa, hwb⟩ |
      ⟨l, a, b, c, rfl, n, hn, idx, hidx, e, he, l', r, p, ch, rfl, rfl, hwr, hwp, hwc⟩ |
      ⟨a, tc, rfl, ⟨i, hi, hwa⟩, htc⟩ |
      ⟨l, a, b, tc, rfl, ⟨n, hn, idx, hidx, d, hd, l', r, p, rfl, rfl, hwr, hwp⟩, htc⟩
    · obtain ⟨wa, h1, h2⟩ := witval i a (Z2BM4.DiagramPairing.below_trans hM hij hj) hwa
      obtain ⟨wb, h3, h4⟩ := witval j b hj hwb
      exact (trueE_lt hM).mpr ⟨wa, wb, h2, h4, rep_lt hM hWrep hj hij h1 h3⟩
    · obtain ⟨hrp, hpc, hc⟩ := side_atom hM hside hn hidx he
      have hp := Z2BM4.DiagramPairing.below_trans hM hpc hc
      obtain ⟨wr, h1, h2⟩ := witval r a (below_of_le_below hM hrp hp) hwr
      obtain ⟨wp, h3, h4⟩ := witval p b hp hwp
      obtain ⟨wc, h5, h6⟩ := witval ch c hc hwc
      exact (trueE_rel hM).mpr ⟨wr, wp, wc, h2, h4, h6, rep_atom hM hWrep hn hidx he h1 h3 h5⟩
    · obtain ⟨wa, h1, h2⟩ := witval i a hi hwa
      obtain ⟨w, hw, hlt⟩ := hWt i hi
      rw [rep_func hWrep _ _ _ h1 hw] at h2
      exact (trueE_lt hM).mpr ⟨w, t, h2, topval tc htc, hlt⟩
    · obtain ⟨hrp, hp⟩ := side_need hM hside hn hidx hd
      obtain ⟨wr, h1, h2⟩ := witval r a (below_of_le_below hM hrp hp) hwr
      obtain ⟨wp, h3, h4⟩ := witval p b hp hwp
      obtain ⟨n', hn', hneed⟩ := hWn
      obtain rfl := len_unique hM hn hn'
      obtain ⟨d', hd', l2, r2, p2, e2, wr', wp', h5, h6, hR⟩ := hneed idx hidx
      rw [at_unique hM hd' hd] at e2
      obtain ⟨rfl, e3⟩ := pinj hM e2
      obtain ⟨rfl, rfl⟩ := pinj hM e3
      rw [rep_func hWrep _ _ _ h1 h5] at h2
      rw [rep_func hWrep _ _ _ h3 h6] at h4
      exact (trueE_rel hM).mpr ⟨wr', wp', t, h2, h4, topval tc htc, hR⟩
  refine ⟨E', sub, funcE', domE', fun I' i v hv => ?_, concl⟩
  rcases (valE' _ v).mp hv with hv | ⟨i', e, -, -, -⟩
  · exact conclHold_mono sub (hF I' i v hv)
  · obtain ⟨rfl, -⟩ := witV_inj hM e
    exact concl

/-- The facts of a justified line are true under an extension of the labelling. -/
theorem just_step {G E : Real M} {size al L m n x : Num M}
    (hRep : Rep S (pair size al) G) (hE : Supply.Func E) (hD : Dom S E) (hB : Base G size E)
    (hF : Fresh S E) (hl : Lines S E L m n) (hmn : below m n) (hj : Just (pair size al) L m x) :
    ∃ E', (∀ y, member y E → member y E') ∧ Supply.Func E' ∧ Dom S E' ∧ Fresh S E' ∧
      ∀ ψ, FactOf x ψ → TrueE S E' ψ := by
  have kt : ∀ ψ, Known L m ψ → TrueE S E ψ := fun ψ =>
    known_true hM hl (fun j hj => Z2BM4.DiagramPairing.below_trans hM hj hmn)
  rcases hj with ⟨φ, rfl, hφ⟩ | ⟨a, b, c, rfl, hab, hbc⟩ | ⟨k, i, a, b, rfl, hk⟩ |
    ⟨k, s, l, p, c, rfl, hsl, hk⟩ |
    ⟨I, φ, rfl, size₁, al₁, cut, K, θ, β, fl, nl, hI, hside, hprem, hconcl⟩
  · refine ⟨E, fun _ h => h, hE, hD, hF, fun ψ hψ => ?_⟩
    rw [factOf_hyp hM hψ]
    exact hyp_true hM hRep hB hφ
  · refine ⟨E, fun _ h => h, hE, hD, hF, fun ψ hψ => ?_⟩
    rw [factOf_trans hM hψ]
    obtain ⟨va, vb, h1, h2, h3⟩ := (trueE_lt hM).mp (kt _ hab)
    obtain ⟨vb', vc, h4, h5, h6⟩ := (trueE_lt hM).mp (kt _ hbc)
    rw [hE _ _ _ h4 h2] at h6
    exact (trueE_lt hM).mpr ⟨va, vc, h1, h5, hS.trans _ _ _ h3 h6⟩
  · refine ⟨E, fun _ h => h, hE, hD, hF, fun ψ hψ => ?_⟩
    rw [factOf_strict hM hψ]
    obtain ⟨vi, va, vb, -, h2, h3, hR⟩ := (trueE_rel hM).mp (kt _ hk)
    exact (trueE_lt hM).mpr ⟨va, vb, h2, h3, hS.strict _ _ _ _ hR⟩
  · refine ⟨E, fun _ h => h, hE, hD, hF, fun ψ hψ => ?_⟩
    rw [factOf_weak hM hψ]
    obtain ⟨vs, vl, h1, h2, h3⟩ := (trueE_lt hM).mp (kt _ hsl)
    obtain ⟨vl', vp, vc, h4, h5, h6, hR⟩ := (trueE_rel hM).mp (kt _ hk)
    rw [hE _ _ _ h4 h2] at hR
    exact (trueE_rel hM).mpr ⟨vs, vp, vc, h1, h5, h6, hS.weak _ _ _ _ _ h3 hR⟩
  · obtain ⟨E', hsub, hE', hD', hF', hc⟩ := reflect_step hM hS hE hD hF kt hI hside hprem
    refine ⟨E', hsub, hE', hD', hF', fun ψ hψ => ?_⟩
    rw [factOf_reflect hM hψ]
    exact conclHold_apply hM hc hI hconcl

omit hS in
/-- The invariant holds at `0`: `E` maps `gen i` to `G i`. -/
theorem base_Q {G : Real M} {size al L n : Num M} (hRep : Rep S (pair size al) G) :
    Q S G L (Z2BM4.DiagramColumns.zero M) n size := by
  obtain ⟨E, hE⟩ := Arith.setOf hM (baseSetF 0 (.var 1))
    (push size (fun _ => Z2BM4.DiagramColumns.zero M)) (fun _ => G)
    (fun x => ∃ i v, x = pair (genV i) v ∧ below i size ∧ Val G i v)
    (fun _ => holds_baseSetF 0 (.var 1))
  have valE : ∀ k v, Val E k v ↔ ∃ i, k = genV i ∧ below i size ∧ Val G i v := by
    intro k v
    refine (hE _).trans ⟨?_, ?_⟩
    · rintro ⟨i, w, e, h⟩
      obtain ⟨rfl, rfl⟩ := pinj hM e
      exact ⟨i, rfl, h⟩
    · rintro ⟨i, rfl, h⟩
      exact ⟨i, v, rfl, h⟩
  refine ⟨E, fun k v w hv hw => ?_, fun k v hv => ?_, fun i hi => ?_, fun I i v hv => ?_,
    fun j hj => absurd hj (Z2BM4.DiagramColumns.below_zero hM j)⟩
  · obtain ⟨i, rfl, -, hv⟩ := (valE _ v).mp hv
    obtain ⟨i', e, -, hw⟩ := (valE _ w).mp hw
    obtain rfl := (pinj hM e).2
    exact rep_func hRep _ _ _ hv hw
  · obtain ⟨i, -, hi, hv⟩ := (valE _ v).mp hv
    obtain ⟨w, hw, hA⟩ := rep_total hM hRep i hi
    rw [rep_func hRep _ _ _ hv hw]
    exact hA
  · obtain ⟨w, hw, -⟩ := rep_total hM hRep i hi
    exact ⟨w, hw, (valE _ w).mpr ⟨i, rfl, hi, hw⟩⟩
  · obtain ⟨i', e, -⟩ := (valE _ v).mp hv
    exact absurd e (tag_ne hM (by decide))

/-- The facts of all lines of a valid list are true under some labelling. -/
theorem lines_all {G : Real M} {size al L : Num M} (hRep : Rep S (pair size al) G)
    (hv : Valid (pair size al) L) :
    ∃ n, Len L n ∧ ∃ E, Supply.Func E ∧ Dom S E ∧ Base G size E ∧ Lines S E L n n := by
  obtain ⟨n, hn, hjust⟩ := hv
  have hQ : ∀ m, Q S G L m n size := by
    refine Arith.induction hM (qF (.var 1) (.var 0) (.var 2) (.var 3))
      (push L (push n (push size (fun _ => Z2BM4.DiagramColumns.zero M))))
      (push G (push S.al (push S.pr (push S.rr (fun _ => G)))))
      (fun m => Q S G L m n size) (fun _ => holds_qF hM _ _ _ _ rfl rfl rfl)
      (base_Q hM hRep) ?_
    rintro m ⟨E, hE, hD, hB, hF, hl⟩
    by_cases hm : below m n
    · obtain ⟨x, hx, hj⟩ := hjust m hm
      obtain ⟨E', sub, hE', hD', hF', ht⟩ := just_step hM hS hRep hE hD hB hF hl hm hj
      exact ⟨E', hE', hD', base_mono sub hB, hF', lines_succ hM (lines_mono sub hl) hx ht⟩
    · exact ⟨E, hE, hD, hB, hF, lines_succ_of_not hM hl hm⟩
  obtain ⟨E, hE, hD, hB, -, hl⟩ := hQ n
  exact ⟨n, hn, E, hE, hD, hB, hl⟩

/-- Soundness of the checker (docs/task.md 1-3-4-3-1): an accepted certificate
for `(d, d')` carries a representation `G` of `d` to a representation `G'` of
`d'` whose last label is below the last label of `G`. -/
theorem sound {d d' c : Num M} (hacc : Accept d d' c) {G : Real M} (hG : Rep S d G) :
    ∃ G', Rep S d' G' ∧ ∃ a a', Last d G a ∧ Last d' G' a' ∧ S.Lt a' a := by
  obtain ⟨L, lab, rfl, hv, size, al, rfl, size', al', rfl, -, -, -, hord, ⟨na, hna, hat⟩,
    s1, hs1b, hs1, s0, hs0, hs0e, a, ha, hlast⟩ := hacc
  obtain ⟨n, hn, E, hE, hD, hB, hl⟩ := lines_all hM hS hG hv
  have ft : ∀ ψ, Facts L ψ → TrueE S E ψ := by
    rintro ψ ⟨n', hn', hk⟩
    obtain rfl := len_unique hM hn' hn
    exact known_true hM hl (fun _ h => h) hk
  obtain ⟨G', hG'⟩ := Arith.setOf hM (compSetF 0 (.var 1))
    (push lab (fun _ => Z2BM4.DiagramColumns.zero M)) (fun _ => E)
    (fun x => ∃ i v, x = pair i v ∧ ∃ t, At lab i t ∧ Val E t v)
    (fun _ => holds_compSetF hM 0 (.var 1))
  have valG : ∀ i v, Val G' i v ↔ ∃ t, At lab i t ∧ Val E t v := by
    intro i v
    refine (hG' _).trans ⟨?_, fun h => ⟨i, v, rfl, h⟩⟩
    rintro ⟨i', v', e, h⟩
    obtain ⟨rfl, rfl⟩ := pinj hM e
    exact h
  have funcG : Supply.Func G' := by
    intro i v w hv hw
    obtain ⟨t, ht, hv⟩ := (valG i v).mp hv
    obtain ⟨t', ht', hw⟩ := (valG i w).mp hw
    rw [at_unique hM ht ht'] at hv
    exact hE _ _ _ hv hw
  obtain ⟨va, vg, h1, h2, h3⟩ := (trueE_lt hM).mp (ft _ hlast)
  refine ⟨G', ⟨size', al', rfl, funcG, fun i hi => ?_, fun j hj i hij => ?_, na, hna,
    fun idx hidx => ?_⟩, ?_⟩
  · rcases (Z2BM4.DiagramColumns.below_succ hM i s1).mp (by rw [hs1]; exact hi) with hi' | rfl
    · obtain ⟨a', ha', b', hb', hf⟩ := hord s1 hs1b i hi'
      obtain ⟨va', vb', h4, -, -⟩ := (trueE_lt hM).mp (ft _ hf)
      exact ⟨va', (valG i va').mpr ⟨a', ha', h4⟩, hD _ _ h4⟩
    · exact ⟨va, (valG _ va).mpr ⟨a, ha, h1⟩, hD _ _ h1⟩
  · obtain ⟨a', ha', b', hb', hf⟩ := hord j hj i hij
    obtain ⟨va', vb', h4, h5, h6⟩ := (trueE_lt hM).mp (ft _ hf)
    exact ⟨va', vb', (valG i va').mpr ⟨a', ha', h4⟩, (valG j vb').mpr ⟨b', hb', h5⟩, h6⟩
  · obtain ⟨e, he, l, r, p, c, rfl, ar, har, ap, hap, ac, hac, hf⟩ := hat idx hidx
    obtain ⟨vr, vp, vc, h4, h5, h6, hR⟩ := (trueE_rel hM).mp (ft _ hf)
    exact ⟨_, he, l, r, p, c, rfl, vr, vp, vc, (valG r vr).mpr ⟨ar, har, h4⟩,
      (valG p vp).mpr ⟨ap, hap, h5⟩, (valG c vc).mpr ⟨ac, hac, h6⟩, hR⟩
  · obtain ⟨g, hg, hge⟩ := hB s0 hs0
    rw [hE _ _ _ h2 hge] at h3
    exact ⟨g, va, ⟨size, al, rfl, s0, hs0e, hg⟩, ⟨size', al', rfl, s1, hs1, (valG s1 va).mpr ⟨a, ha, h1⟩⟩, h3⟩

end Lines

end OneYBounds.Sound
