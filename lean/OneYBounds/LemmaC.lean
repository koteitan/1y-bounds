import OneYBounds.Assemble
import OneYBounds.Final

/-!
# Lemma C'

upper.md §5. In a model of `Π²₁-CA₀`, the reduct has sets that satisfy the supply
sentence `S` (`lemmaC : Final.LemmaC`).

`Top` is the class of the tops at the class top (`Top.exists_top`), `VC` the class
of the values of the terms (`Val.exists_val`), and `ν₀` the least unnamed type
(`Names.gap`).

* Case (a), every name is below `ν₀` (`caseA`): Lemma E (`Good.replace`) with the
  class top replaced by `ν₀`. A query that holds at the class top has a witness
  of height `h_κ`, which is a name and so below `ν₀`.
* Case (b), `ν₁` is the least name above `ν₀` (`caseB`): `Good.good_top` with the
  top `ν₁`. A query that holds at `ν₁` has a witness of height `h_{ν₁} < ν₁`, which
  is a name and so below `ν₀`.

In both cases the next good point above a name below `ν₀` is a name, so it is
below `ν₀`. The good points are unbounded below `ν₀`, and `Assemble.chain` with
`Good.holds_of_good` gives `S`.
-/

namespace OneYBounds.Supplied

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Arith3 (Fm3 inCls Cls)
open Form Check Supply SoundForm Keys Resemble CodeForm Top Good Val Names Assemble
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code IsWellOrder InitialIso)
open Z2BM4.FiniteDiagramCode (Reads)
open Z2BM4.OrdinalTypes (OrdType typeOf Label)

/-! ## Numbers of terms -/

section Arith

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

theorem below_le {a b c : Num M} (h : below a b) (g : Model.le b c) : below a c :=
  (Model.below_iff_succ_le hM).mpr (Model.le_trans hM ((Model.below_iff_succ_le hM).mp h) g)

theorem below_read {w i m : Num M} (h : Reads w (pair i m)) : below m w :=
  below_of_le_of_below hM (Model.le_pair_right hM i m) (reads_below hM h)

/-- A name read from the word of a term of tag 1 has a smaller number. -/
theorem below_tag1 {w i m q : Num M} (h : Reads w (pair i m)) :
    below m (pair (numV 1) (pair q w)) :=
  Z2BM4.DiagramPairing.below_trans hM (below_le hM (below_read hM h) (Model.le_pair_right hM q w))
    (below_pair_succ hM (numV 0) _)

/-- A name read from the word of a term of tag 2 has a smaller number. -/
theorem below_tag2 {w i m q s : Num M} (h : Reads w (pair i m)) :
    below m (pair (numV 2) (pair s (pair q w))) :=
  Z2BM4.DiagramPairing.below_trans hM
    (below_le hM (below_le hM (below_read hM h) (Model.le_pair_right hM q w))
      (Model.le_pair_right hM s _))
    (below_pair_succ hM (numV 1) _)

/-- The first argument of a term has a smaller number. -/
theorem below_head {s x : Num M} (k : Nat) : below s (pair (numV (k + 1)) (pair s x)) :=
  below_of_le_of_below hM (Model.le_pair_left hM s x) (below_pair_succ hM (numV k) _)

end Arith

/-! ## The two cases -/

section Cases

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
variable {T VC : Cls M} {bd : Num (Reduct.reduct M)}
  (hT : ∀ X, inCls X T ↔ Above X bd ∨ StageTop T X)
  (hV : ∀ X, inCls X VC ↔ StageVal T VC X)

include hM hV in
/-- A word that lists, for each parameter below `cut`, a name of its value. -/
theorem exists_word {W : Code (Reduct.reduct M)} {F : Real (Reduct.reduct M)}
    {cut ν : Num (Reduct.reduct M)} (hf : Supply.Func F) (hF : Resemble.Below W F ν cut)
    (named : ∀ d, W.lt d ν → ∃ m, TopR VC m W d d) :
    ∃ w, (∀ i m, Reads w (pair i m) → below i cut ∧ ∃ v, Val F i v ∧ TopR VC m W v v) ∧
      ∀ i, below i cut → ∃ m, Reads w (pair i m) := by
  have hM₂ := Reduct.reduct_models _ hM
  let R : Num (Reduct.reduct M) → Num (Reduct.reduct M) → Prop := fun i m => below i cut ∧
    ∃ v, Val F i v ∧ TopR VC m W v v ∧ ∀ m', below m' m → ¬ TopR VC m' W v v
  obtain ⟨P, hP⟩ := Arith3.setOfCF hM
    (.ex (.ex (.and (.base (.eq (.var 2) (pr (.var 1) (.var 0))))
      (.and (.base (.lt (.var 1) (.var 3))) (.ex (.and (.base (valF 0 (.var 2) (.var 0)))
        (.and (topRF 0 1 2 (.var 1) (.var 0) (.var 0))
          (.all (.imp (.base (.lt (.var 0) (.var 2)))
            (.not (topRF 0 1 2 (.var 0) (.var 1) (.var 1))))))))))))
    ((by simp only [topRF, Fm3.CF, and_self]))
    (fun _ => cut) (push F (push W.field (fun _ => W.order))) (fun _ => VC)
    (fun e => ∃ i m, e = pair i m ∧ R i m)
    (fun e => by
      simp only [Fm3.holds, Fm.holds, holds_valF, holds_topRF, Arith.Tm.val, push_zero,
        push_succ] <;> rfl)
  have col : ∀ i m, column P i m ↔ R i m := by
    intro i m
    show member (pair i m) P ↔ _
    rw [hP]
    constructor
    · rintro ⟨i', m', h, hr⟩
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM₂ h
      exact hr
    · exact fun hr => ⟨i, m, rfl, hr⟩
  have hfun : Z2BM4.FiniteDiagramCode.Functional P cut := by
    intro i hi
    obtain ⟨v, hv, hvν⟩ := hF i hi
    obtain ⟨m₀, hm₀⟩ := named v hvν
    obtain ⟨Nm, hNm⟩ := Arith3.setOfCF hM (topRF 0 0 1 (.var 0) (.var 1) (.var 1))
      ((by simp only [topRF, Fm3.CF, and_self]))
      (fun _ => v) (push W.field (fun _ => W.order)) (fun _ => VC)
      (fun m => TopR VC m W v v) (fun m => holds_topRF 0 0 1 _ _ _)
    obtain ⟨m, hm, hmin⟩ := Z2BM4.FirstGap.leastNumber hM₂ Nm ⟨m₀, (hNm m₀).mpr hm₀⟩
    refine ⟨m, (col i m).mpr ⟨hi, v, hv, (hNm m).mp hm,
      fun m' hm' h => hmin m' hm' ((hNm m').mpr h)⟩, fun m' hm' => ?_⟩
    obtain ⟨-, v', hv', h', hmin'⟩ := (col i m').mp hm'
    obtain rfl := hf i v v' hv hv'
    rcases Z2BM4.DiagramPairing.below_trichotomy hM₂ m' m with h | h | h
    · exact (hmin m' h ((hNm m').mpr h')).elim
    · exact h
    · exact (hmin' m h ((hNm m).mp hm)).elim
  obtain ⟨w, hw⟩ := Z2BM4.FiniteDiagramCode.codeGraph hM₂ P cut hfun
  refine ⟨w, fun i m h => ?_, fun i hi => ?_⟩
  · obtain ⟨hi, hc⟩ := (hw i m).mp h
    obtain ⟨-, v, hv, hn, -⟩ := (col i m).mp hc
    exact ⟨hi, v, hv, hn⟩
  · obtain ⟨m, hm, -⟩ := hfun i hi
    exact ⟨m, (hw i m).mpr ⟨hi, hm⟩⟩

omit hV in
include hM in
theorem size_succ {size cut : Num (Reduct.reduct M)} (h : below cut size) :
    ∃ k, size = succ k := by
  rcases Model.zero_or_succ (Reduct.reduct_models _ hM) size with rfl | h'
  · exact absurd h (Z2BM4.DiagramColumns.below_zero (Reduct.reduct_models _ hM) cut)
  · exact h'

include hM hT hV in
/-- Case (a): every name is below `ν`, the least unnamed point of `W`. -/
theorem caseA {W : Code (Reduct.reduct M)} (wo : IsWellOrder W) {ν : Num (Reduct.reduct M)}
    (fν : member ν W.field)
    (named : ∀ d, W.lt d ν → ∃ m, TopR VC m W d d)
    (unnamed : ∀ m, ¬ TopR VC m W ν ν)
    (all : ∀ n (V : Code (Reduct.reduct M)) p, IsWellOrder V → member p V.field →
      TopR VC n V p p → ∃ r, W.lt r ν ∧ InitialIso V p W r) :
    ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S bd := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨S, hal, -, hlt, hR⟩ := Construct.exists_data hM₂ W wo W.field
  have hU : FixOn W S.rr := hR
  let z := Z2BM4.DiagramColumns.zero (Reduct.reduct M)
  -- the layers up to `bd`
  let Lay : Num (Reduct.reduct M) → Prop := fun l => below l (succ bd)
  have hLay : ∀ l l', Lay l → below l' (succ l) → Lay l' := fun _ _ h h' =>
    Sound.below_of_le_below hM₂ h' h
  have no_above : ∀ {l}, Lay l → ¬ below bd l := by
    intro l hl hb
    rcases (Z2BM4.DiagramColumns.below_succ hM₂ l bd).mp hl with h | h
    · exact Z2BM4.DiagramPairing.below_irrefl hM₂ _ (Z2BM4.DiagramPairing.below_trans hM₂ h hb)
    · subst h
      exact Z2BM4.DiagramPairing.below_irrefl hM₂ _ hb
  have above_of : ∀ {l}, ¬ Lay l → below bd l := by
    intro l hl
    rcases Z2BM4.DiagramPairing.below_trichotomy hM₂ l bd with h | h | h
    · exact (hl ((Z2BM4.DiagramColumns.below_succ hM₂ l bd).mpr (.inl h))).elim
    · exact (hl ((Z2BM4.DiagramColumns.below_succ hM₂ l bd).mpr (.inr h))).elim
    · exact h
  -- the keys that hold at the class top
  obtain ⟨N, hN⟩ := Arith3.setOfCF hM
    (.ex (.ex (.ex (.and (.base (.eq (.var 3) (keyT (.var 2) (.var 1) (.var 0) (.var 4))))
      (topRF 0 0 1 (.var 2) (.var 1) (.var 0))))))
    ((by simp only [topRF, Fm3.CF, and_self]))
    (fun _ => z) (push W.field (fun _ => W.order)) (fun _ => T)
    (fun e => ∃ l ζ x, e = key l ζ x z ∧ TopR T l W ζ x)
    (fun e => by
      simp only [Fm3.holds, Fm.holds, holds_topRF, Arith.Tm.val, push_zero, push_succ] <;> rfl)
  have hNkey : ∀ l ζ x, RH N l ζ x z ↔ TopR T l W ζ x := by
    intro l ζ x
    show member (key l ζ x z) N ↔ _
    rw [hN]
    constructor
    · rintro ⟨l', ζ', x', h, ht⟩
      obtain ⟨h1, h2⟩ := Z2BM4.DiagramPairing.injective hM₂ h
      obtain ⟨h3, h4⟩ := Z2BM4.DiagramPairing.injective hM₂ h2
      obtain ⟨h5, -⟩ := Z2BM4.DiagramPairing.injective hM₂ h4
      rw [h1, h3, h5]
      exact ht
    · exact fun h => ⟨l, ζ, x, rfl, h⟩
  -- a key holds at the class top exactly when the rule of `Top` holds
  have top_iff : ∀ l ζ x, Lay l → (ζ = x ∨ W.lt ζ x) → member x W.field → (TopR T l W ζ x ↔
      ∀ size al cut nl F, DiagOK size al cut l nl → Params W F ζ x cut l nl →
        SatK T W F size al cut nl → Sat W S.rr x size al cut nl F) := by
    intro l ζ x hl hζx fx
    have fζ : member ζ W.field := by
      rcases hζx with rfl | h
      · exact fx
      · exact h.1
    obtain ⟨X, ex⟩ := exists_enc hM₂ l W ζ x
    constructor
    · intro h
      rcases (hT X).mp (TopIso.mem_of_topR hM hT ex wo fζ fx h) with
        ⟨f, o, l', a, b, e, hab⟩ | ⟨f, o, l', a, b, e, -, -, hall⟩
      · obtain ⟨rfl, -⟩ := enc_eq hM ex e
        exact (no_above hl hab).elim
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ex e
      exact fun size al cut nl F hok hpar hsat => hall size al cut nl F hok hpar hsat S.rr hU
    · intro h
      have hX : inCls X T := (hT X).mpr (.inr ⟨W.field, W.order, l, ζ, x, ex, wo, ⟨fζ, fx, hζx⟩,
        fun size al cut nl F hok hpar hsat U' hU' =>
          sat_fix hM₂ wo hU hU' (h size al cut nl F hok hpar hsat)⟩)
      exact ⟨X, W.field, W.order, ζ, x, ex, hX, wo, fζ, fx, InitialIso.refl hM₂ W ζ,
        InitialIso.refl hM₂ W x⟩
  have hP : ∀ l ζ x, Lay l → (ζ = x ∨ W.lt ζ x) → W.lt x ν → (RH N l ζ x z ↔
      ∀ size al cut nl F, DiagOK size al cut l nl → Params W F ζ x cut l nl →
        SatK T W F size al cut nl → Sat W S.rr x size al cut nl F) :=
    fun l ζ x hl hζx hxν => (hNkey l ζ x).trans (top_iff l ζ x hl hζx hxν.1)
  -- a query that holds at the class top has a witness below `ν`
  have hstar : ∀ size al cut nl F K θ, DiagOK size al cut K nl → Params W F θ ν cut K nl →
      (SatK T W F size al cut nl ↔ SatMix W S.rr N ν z size al cut nl F) := by
    intro size al cut nl F K θ hok hpar
    constructor
    · rintro ⟨f', o', G', w', hf', hin', hinc', hag', hat', hnd'⟩
      obtain ⟨hfF, hbF, -⟩ := hpar
      obtain ⟨wd, hwd1, hwd2⟩ := exists_word hM hV hfF hbF named
      obtain ⟨k, rfl⟩ := size_succ hM hok.1
      have hk := (Z2BM4.DiagramColumns.below_succ hM₂ k k).mpr (.inr rfl)
      obtain ⟨vk, hvk, fvk⟩ := hin' k hk
      have hwin : WinK VC T (pair (numV 1) (pair (query (succ k) al cut nl) wd)) wd (succ k)
          al cut nl ⟨f', o'⟩ vk := by
        refine ⟨f', o', G', w', hf', hin', hinc', fun i hi m hm => ?_, hat', hnd',
          bnd_last hM₂ hf' hinc' hvk⟩
        obtain ⟨-, v, hv, hn⟩ := hwd1 i m hm
        obtain ⟨u, hu, -⟩ := hin' i (Z2BM4.DiagramPairing.below_trans hM₂ hi hok.1)
        have iso := hag' i hi v u hv hu
        exact ⟨u, hu, below_tag1 hM₂ hm, topR_transfer hM hn iso iso⟩
      obtain ⟨p, -, fp, hpn, hwinp⟩ := val_winK hM hV w' fvk hwin
      obtain ⟨r, hrν, ipr⟩ := all _ _ p w' fp hpn
      obtain ⟨f₂, o₂, G₂, w₂, hf₂, hin₂, hinc₂, hpar₂, hat₂, hnd₂, hbnd₂⟩ := hwinp
      obtain ⟨P, hP, hcol⟩ := exists_isoRel hM₂ w₂ wo
      have himg : ∀ i, below i (succ k) → ∃ u u', Val G₂ i u ∧ column P u u' ∧ W.lt u' ν := by
        intro i hi
        obtain ⟨u, hu, hle⟩ := hbnd₂ i hi
        obtain ⟨u₁, hu₁, fu⟩ := hin₂ i hi
        obtain rfl := hf₂ i u u₁ hu hu₁
        obtain ⟨u', hu'r, iu⟩ := img_of_leIso hM₂ w' wo hle ipr
        have hu'ν : W.lt u' ν := by
          rcases hu'r with rfl | h
          · exact hrν
          · exact wo.trans h hrν
        exact ⟨u, u', hu, (hcol u u').mpr ⟨fu, hu'ν.1, iu⟩, hu'ν⟩
      obtain ⟨G, hfG, hto, hbl, hinc, hatm, hndm⟩ := transfer hM₂ hP hf₂ hok himg hinc₂
      obtain ⟨U₂, hU₂⟩ := exists_fix hM₂ ⟨f₂, o₂⟩ w₂
      refine ⟨G, hfG, fun i hi v hv => ?_, hbl, hinc,
        hatm (fun l x y c x' y' c' hx hy hc h =>
          (Transport.transport hM₂ w₂ hU₂ hU hP l x y c x' y' c' hx hy hc).mp h) (hat₂ U₂ hU₂),
        hndm (R := fun l x y => TopR T l ⟨f₂, o₂⟩ x y) (R' := fun l x y => RH N l x y z)
          (fun l x y x' y' hx hy h => (hNkey l x' y').mpr
            (topR_transfer hM h ((hcol x x').mp hx).2.2 ((hcol y y').mp hy).2.2)) hnd₂⟩
      -- the parameters agree
      have hic := Z2BM4.DiagramPairing.below_trans hM₂ hi hok.1
      obtain ⟨m, hm⟩ := hwd2 i hi
      obtain ⟨-, v', hv', hn⟩ := hwd1 i m hm
      obtain rfl := hfF i v v' hv hv'
      obtain ⟨u, hu, -, hr⟩ := hpar₂ i hi m hm
      obtain ⟨u₁, hu₁, fu⟩ := hin₂ i hic
      obtain rfl := hf₂ i u u₁ hu hu₁
      obtain ⟨v₁, hv₁, hvν⟩ := hbF i hi
      obtain rfl := hfF i v v₁ hv hv₁
      exact hto i u v hic hu ((hcol u v).mpr ⟨fu, hvν.1, topR_unique hM hV hr hn⟩)
    · rintro ⟨G, hf, hag, hbl, hinc, hat, hnd⟩
      refine ⟨W.field, W.order, G, wo, hf, fun i hi => ?_, hinc, fun i hi v w hv hw => ?_,
        fun U' hU' => atoms_map (fun _ _ _ _ h => fix_agree hM₂ wo hU hU' h) hat,
        needsR_map (R := fun l x y => RH N l x y z) (fun l x y h => (hNkey l x y).mp h) hnd⟩
      · obtain ⟨v, hv, hlt⟩ := hbl i hi
        exact ⟨v, hv, hlt.1⟩
      · obtain rfl := hf i v w (hag i hi v hv) hw
        exact InitialIso.refl hM₂ W v
  have hstar' : ∀ size al cut nl F K θ, Lay K → DiagOK size al cut K nl →
      Params W F θ ν cut K nl →
      (SatK T W F size al cut nl ↔ SatMix W S.rr N ν z size al cut nl F) :=
    fun size al cut nl F K θ _ hok hpar => hstar size al cut nl F K θ hok hpar
  have agree := Good.replace hM₂ wo hU fν Lay hLay
    (fun size al cut nl F => SatK T W F size al cut nl) hP hstar'
  -- `ν` is a good point of the class top
  have goodν : GoodK T W ν := by
    intro K
    by_cases hK : Lay K
    · exact (top_iff K ν ν hK (.inl rfl) fν).mpr fun size al cut nl F hok hpar hsat =>
        Good.sat_down hM₂ wo hU fν Lay hLay (fun size al cut nl F => SatK T W F size al cut nl)
          hP hstar' hK hok hpar hsat
    · exact TopIso.topR_above hM hT wo fν fν (above_of hK)
  have goodA : ∀ δ, W.lt δ ν → GoodK T W δ → GoodB W S.rr ν δ bd :=
    fun δ hδ hg => ⟨hδ, fun K hK =>
      (agree K δ δ hK (.inl rfl) hδ).mpr ((hNkey K δ δ).mpr (hg K))⟩
  have unb : ∀ g, W.lt g ν → ∃ δ, W.lt g δ ∧ W.lt δ ν ∧ GoodB W S.rr ν δ bd := by
    intro g hg
    obtain ⟨t, ht⟩ := named g hg
    obtain ⟨p, hgp, hpν, hgood, hname⟩ := val_goodK hM hV wo ht hg goodν
    have hpν' : W.lt p ν := by
      rcases hpν with rfl | h
      · exact (unnamed _ hname).elim
      · exact h
    exact ⟨p, hgp, hpν', goodA p hpν' hgood⟩
  have some : ∃ δ, W.lt δ ν ∧ GoodB W S.rr ν δ bd := by
    obtain ⟨E, hE⟩ := exists_empty hM₂
    have hwin : WinK VC T (pair (numV 1) (pair (query z (pair z z) z (pair z z)) z)) z z
        (pair z z) z (pair z z) W ν :=
      ⟨W.field, W.order, E, wo, fun _ _ _ h => absurd h (hE _),
        fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM₂ i),
        fun j hj => absurd hj (Z2BM4.DiagramColumns.below_zero hM₂ j),
        fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM₂ i),
        fun U _ => atoms_nil hM₂ U E, needsR_nil hM₂ _ E,
        fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM₂ i)⟩
    obtain ⟨p, hpν, -, hname, -⟩ := val_winK hM hV wo fν hwin
    have hpν' : W.lt p ν := by
      rcases hpν with rfl | h
      · exact (unnamed _ hname).elim
      · exact h
    obtain ⟨δ, -, hδν, hδ⟩ := unb p hpν'
    exact ⟨δ, hδν, hδ⟩
  obtain ⟨c, hf, htot, hgood, hinc⟩ := chain hM₂ wo some unb
  exact ⟨_, Good.holds_of_good hM₂ wo hal hlt hR hf htot hgood hinc⟩

include hM hV in
/-- Case (b): `β` is the least name above `ν`, the least unnamed point of `W`. -/
theorem caseB {W : Code (Reduct.reduct M)} (wo : IsWellOrder W) {ν β s : Num (Reduct.reduct M)}
    (hνβ : W.lt ν β)
    (named : ∀ d, W.lt d ν → ∃ m, TopR VC m W d d)
    (unnamed : ∀ m, ¬ TopR VC m W ν ν)
    (hs : TopR VC s W β β)
    (gapb : ∀ m d, W.lt d β → TopR VC m W d d → W.lt d ν) :
    ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S bd := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨S, hal, -, hlt, hR⟩ := Construct.exists_data hM₂ W wo W.field
  have hU : FixOn W S.rr := hR
  let z := Z2BM4.DiagramColumns.zero (Reduct.reduct M)
  have fν := hνβ.1
  have fβ := hνβ.2.1
  -- a query that holds at `β` has a witness below `ν`
  have hwit : ∀ size al cut nl F K θ, DiagOK size al cut K nl → Params W F θ ν cut K nl →
      Sat W S.rr β size al cut nl F → SatMix W S.rr S.rr ν β size al cut nl F := by
    rintro size al cut nl F K θ hok ⟨hfF, hbF, -⟩ ⟨G, hf, hag, hbl, hinc, hat, hnd⟩
    obtain ⟨wd, hwd1, hwd2⟩ := exists_word hM hV hfF hbF named
    obtain ⟨k, rfl⟩ := size_succ hM hok.1
    have hk := (Z2BM4.DiagramColumns.below_succ hM₂ k k).mpr (.inr rfl)
    obtain ⟨vk, hvk, hvkβ⟩ := hbl k hk
    have hwin : WinS VC (pair (numV 2) (pair s (pair (query (succ k) al cut nl) wd))) s wd
        (succ k) al cut nl W vk := by
      refine ⟨W.field, W.order, β, wo, fβ, ⟨below_head hM₂ 1, hs⟩, S.rr, hU, G, hf,
        fun i hi m hm => ?_, hbl, hinc, hat, hnd, bnd_last hM₂ hf hinc hvk⟩
      obtain ⟨-, v, hv, hn⟩ := hwd1 i m hm
      exact ⟨v, hag i hi v hv, below_tag2 hM₂ hm, hn⟩
    obtain ⟨p, hpvk, -, hpn, hwinp⟩ := val_winS hM hV wo hvkβ.1 hwin
    have hpβ : W.lt p β := by
      rcases hpvk with rfl | h
      · exact hvkβ
      · exact wo.trans h hvkβ
    have hpν := gapb _ p hpβ hpn
    obtain ⟨f₂, o₂, b₂, w₂, fb₂, ⟨-, hs₂⟩, U₂, hU₂, G₂, hf₂, hpar₂, hbl₂, hinc₂, hat₂, hnd₂,
      hbnd₂⟩ := hwinp
    obtain ⟨P, hP, hcol⟩ := exists_isoRel hM₂ w₂ wo
    have hbβ : column P b₂ β := (hcol b₂ β).mpr ⟨fb₂, fβ, topR_unique hM hV hs₂ hs⟩
    have himg : ∀ i, below i (succ k) → ∃ u u', Val G₂ i u ∧ column P u u' ∧ W.lt u' ν := by
      intro i hi
      obtain ⟨u, hu, y, hy, iy⟩ := hbnd₂ i hi
      obtain ⟨u₁, hu₁, hlt₁⟩ := hbl₂ i hi
      obtain rfl := hf₂ i u u₁ hu hu₁
      have hyν : W.lt y ν := by
        rcases hy with rfl | h
        · exact hpν
        · exact wo.trans h hpν
      exact ⟨u, y, hu, (hcol u y).mpr ⟨hlt₁.1, hyν.1, iy⟩, hyν⟩
    obtain ⟨G', hfG, hto, hbl', hinc', hatm, hndm⟩ := transfer hM₂ hP hf₂ hok himg hinc₂
    refine ⟨G', hfG, fun i hi v hv => ?_, hbl', hinc',
      hatm (fun l x y c x' y' c' hx hy hc h =>
        (Transport.transport hM₂ w₂ hU₂ hU hP l x y c x' y' c' hx hy hc).mp h) hat₂,
      hndm (R := fun l x y => RH U₂ l x y b₂) (R' := fun l x y => RH S.rr l x y β)
        (fun l x y x' y' hx hy h =>
          (Transport.transport hM₂ w₂ hU₂ hU hP l x y b₂ x' y' β hx hy hbβ).mp h) hnd₂⟩
    -- the parameters agree
    have hic := Z2BM4.DiagramPairing.below_trans hM₂ hi hok.1
    obtain ⟨m, hm⟩ := hwd2 i hi
    obtain ⟨-, v', hv', hn⟩ := hwd1 i m hm
    obtain rfl := hfF i v v' hv hv'
    obtain ⟨u, hu, -, hr⟩ := hpar₂ i hi m hm
    obtain ⟨u₁, hu₁, hlt₁⟩ := hbl₂ i hic
    obtain rfl := hf₂ i u u₁ hu hu₁
    obtain ⟨v₁, hv₁, hvν⟩ := hbF i hi
    obtain rfl := hfF i v v₁ hv hv₁
    exact hto i u v hic hu ((hcol u v).mpr ⟨hlt₁.1, hvν.1, topR_unique hM hV hr hn⟩)
  obtain ⟨goodν, -⟩ := Good.good_top hM₂ wo hU hνβ hwit
  have unb : ∀ g, W.lt g ν → ∃ δ, W.lt g δ ∧ W.lt δ ν ∧ GoodB W S.rr β δ bd := by
    intro g hg
    obtain ⟨t, ht⟩ := named g hg
    have hGS : GoodS VC (pair (numV 4) (pair s t)) s W ν :=
      ⟨W.field, W.order, β, ν, wo, ⟨fβ, fν⟩, ⟨below_head hM₂ 3, hs⟩, InitialIso.refl hM₂ W ν,
        S.rr, hU, goodν⟩
    obtain ⟨p, hgp, hpν, hgood, hname⟩ := val_goodS hM hV wo ht hg hGS
    have hpν' : W.lt p ν := by
      rcases hpν with rfl | h
      · exact (unnamed _ hname).elim
      · exact h
    refine ⟨p, hgp, hpν', wo.trans hpν' hνβ, fun K _ => ?_⟩
    obtain ⟨f₃, o₃, b₃, x₃, w₃, ⟨fb₃, fx₃⟩, ⟨-, hs₃⟩, ix, U₃, hU₃, -, hgood₃⟩ := hgood
    obtain ⟨P, hP, hcol⟩ := exists_isoRel hM₂ w₃ wo
    have hxp : column P x₃ p := (hcol x₃ p).mpr ⟨fx₃, hpν'.1, ix.symm hM₂⟩
    exact (Transport.transport hM₂ w₃ hU₃ hU hP K x₃ x₃ b₃ p p β hxp hxp
      ((hcol b₃ β).mpr ⟨fb₃, fβ, topR_unique hM hV hs₃ hs⟩)).mp (hgood₃ K)
  have some : ∃ δ, W.lt δ ν ∧ GoodB W S.rr β δ bd := by
    obtain ⟨E, hE⟩ := exists_empty hM₂
    have hwin : WinS VC (pair (numV 2) (pair s (pair (query z (pair z z) z (pair z z)) z))) s z z
        (pair z z) z (pair z z) W ν :=
      ⟨W.field, W.order, β, wo, fβ, ⟨below_head hM₂ 1, hs⟩, S.rr, hU, E,
        fun _ _ _ h => absurd h (hE _),
        fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM₂ i),
        fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM₂ i),
        fun j hj => absurd hj (Z2BM4.DiagramColumns.below_zero hM₂ j),
        atoms_nil hM₂ _ E, needsR_nil hM₂ _ E,
        fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM₂ i)⟩
    obtain ⟨p, hpν, -, hname, -⟩ := val_winS hM hV wo fν hwin
    have hpν' : W.lt p ν := by
      rcases hpν with rfl | h
      · exact (unnamed _ hname).elim
      · exact h
    obtain ⟨δ, -, hδν, hδ⟩ := unb p hpν'
    exact ⟨δ, hδν, hδ⟩
  obtain ⟨c, hf, htot, hgood, hinc⟩ := chain hM₂ wo some unb
  exact ⟨_, Good.holds_of_good hM₂ wo hal hlt hR hf htot hgood hinc⟩

end Cases

/-! ## Lemma C' -/

/-- Lemma C' from the comprehension of Π²₀-CA₀ and the two recursions that
build `Top` and `VC`. Lemma B (`ClassRec.exists_fix`) is used for nothing else. -/
theorem lemmaC_rec (M : Structure.{0,0,0,0} sig₃) (hM : Theory.Models M (theory₃ 0))
    (bd : Tm) (fixT : ClassRec.RecFix M (.base Top.ltFm) (Top.stageBF bd))
    (fixV : ClassRec.RecFix M (.base Top.ltLayerFm) Val.stageValF) (ν : Nat → Num (Reduct.reduct M)) :
    ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S (bd.val ν) := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨T, hT⟩ := exists_top hM bd fixT ν
  obtain ⟨VC, hV⟩ := exists_val hM fixV T
  obtain ⟨a, hna, hbelow, hcase⟩ := gap hM hV
  obtain ⟨L₀, rfl⟩ := Quotient.exists_rep a
  have named : ∀ {W : Code (Reduct.reduct M)} (wo : IsWellOrder W) {ν : Num (Reduct.reduct M)}
      (fν : member ν W.field), typeOf (Reduct.reduct_models _ hM) ⟨W, wo, ν, fν⟩ = ⟦L₀⟧ →
      ∀ d, W.lt d ν → ∃ m, TopR VC m W d d := by
    intro W wo ν fν he d hd
    obtain ⟨m, hm⟩ := hbelow (typeOf (Reduct.reduct_models _ hM) ⟨W, wo, d, hd.1⟩)
      (he ▸ (Z2BM4.OrdinalTypes.points_compare _ W wo hd.1 fν).mp hd)
    exact ⟨m, (raw_iff hM ⟨W, wo, d, hd.1⟩).mp hm⟩
  have unnamed : ∀ {W : Code (Reduct.reduct M)} (wo : IsWellOrder W) {ν : Num (Reduct.reduct M)}
      (fν : member ν W.field), typeOf (Reduct.reduct_models _ hM) ⟨W, wo, ν, fν⟩ = ⟦L₀⟧ →
      ∀ m, ¬ TopR VC m W ν ν := by
    intro W wo ν fν he m hm
    exact hna ⟨m, he ▸ (raw_iff hM ⟨W, wo, ν, fν⟩).mpr hm⟩
  rcases hcase with hall | ⟨b, ⟨s, hs⟩, hab, hb⟩
  · exact caseA hM hT hV L₀.wellOrder L₀.inField (named _ _ rfl) (unnamed _ _ rfl)
      fun n V p wV fp h => hall _ ⟨n, (raw_iff hM ⟨V, wV, p, fp⟩).mpr h⟩
  · obtain ⟨L₁, rfl⟩ := Quotient.exists_rep b
    obtain ⟨r, hr, ir⟩ : Z2BM4.OrdinalChart.Below L₀.code L₀.point L₁.code L₁.point := hab
    have he : typeOf (Reduct.reduct_models _ hM) ⟨L₁.code, L₁.wellOrder, r, hr.1⟩ = ⟦L₀⟧ :=
      (Z2BM4.OrdinalTypes.type_eq _).mpr (ir.symm hM₂)
    refine caseB hM hV L₁.wellOrder hr (named _ _ he) (unnamed _ _ he) ((raw_iff hM L₁).mp hs)
      fun m d hd h => ?_
    have h1 := hb (typeOf (Reduct.reduct_models _ hM) ⟨L₁.code, L₁.wellOrder, d, hd.1⟩)
      ((Z2BM4.OrdinalTypes.points_compare _ _ L₁.wellOrder hd.1 L₁.inField).mp hd)
      ⟨m, (raw_iff hM _).mpr h⟩
    rw [← he] at h1
    exact (Z2BM4.OrdinalTypes.points_compare _ _ L₁.wellOrder hd.1 hr.1).mpr h1

/-- Lemma C' for Π²₁-CA₀: a model of Π²₁-CA₀ is a model of Π²₀-CA₀ in which
every class-free recursion has a solution. -/
theorem lemmaC : Final.LemmaC := fun M hM bd =>
  lemmaC_rec M (fun _ h => hM _ (theory₃_step h)) (.var 0)
    (ClassRec.recFix_of_one hM (lt := .base Top.ltFm) trivial (Top.stageBF_CF _))
    (ClassRec.recFix_of_one hM (lt := .base Top.ltLayerFm) trivial Val.stageValF_CF) fun _ => bd

open OneY.Numeric in
/-- The upper bound `|1-Y| < |Π²₁-CA₀|`, from Lemma C' and the well-foundedness of
the expansion (`WellFounded Step`, the one remaining hypothesis). -/
theorem upperBound (hWF : WellFounded Step) : UpperBound := Final.upperBound lemmaC hWF

end OneYBounds.Supplied
