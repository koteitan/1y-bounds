import OneYBounds.Names

/-!
# Moving witnesses, and the chain of good points

Lemmas at the level of a model of `Z2` for upper.md §5 items 4–6.

* `transfer`: a witness of a query in a code `V` moves along a partial
  isomorphism `P` into a code `W` when its values have images below `γ`; its
  atoms and needs move with any reading that `P` preserves.
* `fix_agree`: two fixed points of the rule along one code agree.
* `chain`: if the good points of a top `β` are unbounded below `ν`, there is an
  increasing sequence of good points (the chain `c` of (S4)).
-/

namespace OneYBounds.Assemble

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Form Check Supply SoundForm Keys Resemble CodeForm Good Val
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code IsWellOrder InitialIso)

variable {M : Structure.{0,0,0,0} sig}

/-- Needs read by a relation `R l x y` on the values at the root and the peak. -/
def NeedsR (R : Num M → Num M → Num M → Prop) (G : Real M) (nl : Num M) : Prop :=
  ∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p,
    d = pair l (pair r p) ∧ ∃ x y, Val G r x ∧ Val G p y ∧ R l x y

theorem atoms_map {A A' G : Real M} {al : Num M}
    (h : ∀ l a b c, RH A l a b c → RH A' l a b c) : Atoms A G al → Atoms A' G al := by
  rintro ⟨n, hn, hats⟩
  refine ⟨n, hn, fun idx hi => ?_⟩
  obtain ⟨e, he, l, r, p, c, rfl, a, b, cc, ha, hb, hc, hR⟩ := hats idx hi
  exact ⟨_, he, l, r, p, c, rfl, a, b, cc, ha, hb, hc, h l a b cc hR⟩

theorem needsR_map {R R' : Num M → Num M → Num M → Prop} {G : Real M} {nl : Num M}
    (h : ∀ l x y, R l x y → R' l x y) : NeedsR R G nl → NeedsR R' G nl := by
  rintro ⟨n, hn, hnds⟩
  refine ⟨n, hn, fun idx hi => ?_⟩
  obtain ⟨d, hd, l, r, p, rfl, x, y, hx, hy, hR⟩ := hnds idx hi
  exact ⟨_, hd, l, r, p, rfl, x, y, hx, hy, h l x y hR⟩

variable (hM : Theory.Models M Z2)
include hM

/-- The empty list has no atoms to check. -/
theorem atoms_nil (A G : Real M) :
    Atoms A G (pair (Z2BM4.DiagramColumns.zero M) (Z2BM4.DiagramColumns.zero M)) :=
  ⟨_, ⟨_, rfl⟩, fun idx h => absurd h (Z2BM4.DiagramColumns.below_zero hM idx)⟩

/-- The empty list has no needs to check. -/
theorem needsR_nil (R : Num M → Num M → Num M → Prop) (G : Real M) :
    NeedsR R G (pair (Z2BM4.DiagramColumns.zero M) (Z2BM4.DiagramColumns.zero M)) :=
  ⟨_, ⟨_, rfl⟩, fun idx h => absurd h (Z2BM4.DiagramColumns.below_zero hM idx)⟩

theorem exists_empty : ∃ E : Real M, ∀ x, ¬ member x E := by
  obtain ⟨E, hE⟩ := Arith.setOf hM .ff (fun _ => Z2BM4.DiagramColumns.zero M)
    (fun _ => Classical.choice (M.nonempty _)) (fun _ => False) (fun _ => Iff.rfl)
  exact ⟨E, fun x h => (hE x).mp h⟩

/-- Fixed points of the rule along one code agree. -/
theorem fix_agree {W : Code M} (wo : IsWellOrder W) {U U' : Real M} (hU : FixOn W U)
    (hU' : FixOn W U') {K θ a b : Num M} (h : RH U K θ a b) : RH U' K θ a b := by
  obtain ⟨hθa, hab, -⟩ := (hU K θ a b).mp h
  have fθ : member θ W.field := by
    rcases hθa with rfl | h
    · exact hab.1
    · exact h.1
  obtain ⟨P, hP, hcol⟩ := Names.exists_isoRel hM wo wo
  have refl : ∀ x, member x W.field → column P x x :=
    fun x fx => (hcol x x).mpr ⟨fx, fx, InitialIso.refl hM W x⟩
  exact (Transport.transport hM wo hU hU' hP K θ a b θ a b (refl θ fθ) (refl a hab.1)
    (refl b hab.2.1)).mp h

/-- A satisfied query does not depend on the fixed point it reads. -/
theorem sat_fix {W : Code M} (wo : IsWellOrder W) {U U' : Real M} (hU : FixOn W U)
    (hU' : FixOn W U') {γ size al cut nl : Num M} {F : Real M} :
    Sat W U γ size al cut nl F → Sat W U' γ size al cut nl F := by
  rintro ⟨G, hf, hag, hbl, hinc, hat, hnd⟩
  exact ⟨G, hf, hag, hbl, hinc, atoms_map (fun _ _ _ _ h => fix_agree hM wo hU hU' h) hat,
    needsR_map (R := fun l x y => RH U l x y γ) (fun _ _ _ h => fix_agree hM wo hU hU' h) hnd⟩

/-- A value of type at most that of `p`, with `p` of the type of `r`, has an image
at most `r`. -/
theorem img_of_leIso {A V W : Code M} {u p r : Num M} (wV : IsWellOrder V)
    (wW : IsWellOrder W) (h : LeIso A u V p) (i : InitialIso V p W r) :
    ∃ u', (u' = r ∨ W.lt u' r) ∧ InitialIso A u W u' := by
  obtain ⟨y, hy, iy⟩ := h
  rcases hy with rfl | hy
  · exact ⟨r, .inl rfl, iy.trans hM i⟩
  · obtain ⟨q, hq, iq⟩ := i.restrict hM wV.trans wW.trans hy
    exact ⟨q, .inr hq, iy.trans hM iq⟩

/-- A witness moves along a partial isomorphism when its values have images below
`γ`. Its atoms and needs move with every reading that the isomorphism preserves. -/
theorem transfer {V W : Code M} {P G : Real M} {size al cut K nl γ : Num M}
    (hP : Transport.PIso V W P) (hf : Supply.Func G) (hok : DiagOK size al cut K nl)
    (himg : ∀ i, below i size → ∃ u u', Val G i u ∧ column P u u' ∧ W.lt u' γ)
    (hinc : Inc V G size) :
    ∃ G', Supply.Func G' ∧
      (∀ i u u', below i size → Val G i u → column P u u' → Val G' i u') ∧
      Resemble.Below W G' γ size ∧ Inc W G' size ∧
      (∀ {A A' : Real M}, (∀ l x y z x' y' z', column P x x' → column P y y' → column P z z' →
        RH A l x y z → RH A' l x' y' z') → Atoms A G al → Atoms A' G' al) ∧
      (∀ {R R' : Num M → Num M → Num M → Prop}, (∀ l x y x' y', column P x x' →
        column P y y' → R l x y → R' l x' y') → NeedsR R G nl → NeedsR R' G' nl) := by
  obtain ⟨G', hG'⟩ := Transport.exists_comp hM P G size
  have hto : ∀ i u u', below i size → Val G i u → column P u u' → Val G' i u' :=
    fun i u u' hi hu hp => (hG' i u').mpr ⟨hi, u, hu, hp⟩
  have img : ∀ i u, below i size → Val G i u → ∃ u', column P u u' ∧ Val G' i u' ∧ W.lt u' γ := by
    intro i u hi hu
    obtain ⟨u₁, u', hu₁, hp, hlt⟩ := himg i hi
    obtain rfl := hf i u u₁ hu hu₁
    exact ⟨u', hp, hto i u u' hi hu hp, hlt⟩
  obtain ⟨-, ⟨n0, hn0, hav⟩, ⟨m0, hm0, hnv⟩⟩ := hok
  refine ⟨G', ?_, hto, ?_, ?_, ?_, ?_⟩
  · intro i v w hv hw
    obtain ⟨-, u, hu, hp⟩ := (hG' i v).mp hv
    obtain ⟨-, u₂, hu₂, hp₂⟩ := (hG' i w).mp hw
    obtain rfl := hf i u u₂ hu hu₂
    exact ((hP.iso u v u w hp hp₂).1).mp rfl
  · intro i hi
    obtain ⟨u, -, hu, -⟩ := himg i hi
    obtain ⟨u', -, hv, hlt⟩ := img i u hi hu
    exact ⟨u', hv, hlt⟩
  · intro j hj i hij
    obtain ⟨a, b, ha, hb, hab⟩ := hinc j hj i hij
    have hi := Z2BM4.DiagramPairing.below_trans hM hij hj
    obtain ⟨a', hpa, ha', -⟩ := img i a hi ha
    obtain ⟨b', hpb, hb', -⟩ := img j b hj hb
    exact ⟨a', b', ha', hb', ((hP.iso a a' b b' hpa hpb).2).mp hab⟩
  · rintro A A' hmap ⟨n, hn, hats⟩
    obtain rfl := len_unique hM hn hn0
    refine ⟨n, hn, fun idx hidx => ?_⟩
    obtain ⟨e, he, l, r, p, c, rfl, a, b, cc, ha, hb, hc, hR⟩ := hats idx hidx
    obtain ⟨e', he', l', r', p', c', h1, hrp, hpc, hcs⟩ := hav idx hidx
    obtain rfl := at_unique hM he he'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, h3⟩ := Z2BM4.DiagramPairing.injective hM h2
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h3
    have hps := Z2BM4.DiagramPairing.below_trans hM hpc hcs
    have hrs := Sound.below_of_le_below hM hrp hps
    obtain ⟨a', hpa, ha', -⟩ := img _ a hrs ha
    obtain ⟨b', hpb, hb', -⟩ := img _ b hps hb
    obtain ⟨c'', hpc', hc', -⟩ := img _ cc hcs hc
    exact ⟨_, he, _, _, _, _, rfl, a', b', c'', ha', hb', hc', hmap _ a b cc a' b' c'' hpa hpb hpc' hR⟩
  · rintro R R' hmap ⟨n, hn, hnds⟩
    obtain rfl := len_unique hM hn hm0
    refine ⟨n, hn, fun idx hidx => ?_⟩
    obtain ⟨d, hd, l, r, p, rfl, x, y, hx, hy, hR⟩ := hnds idx hidx
    obtain ⟨d', hd', l', r', p', h1, hrp, hps, -, -⟩ := hnv idx hidx
    obtain rfl := at_unique hM hd hd'
    obtain ⟨rfl, h2⟩ := Z2BM4.DiagramPairing.injective hM h1
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h2
    have hrs := Sound.below_of_le_below hM hrp hps
    obtain ⟨x', hpx, hx', -⟩ := img _ x hrs hx
    obtain ⟨y', hpy, hy', -⟩ := img _ y hps hy
    exact ⟨_, hd, _, _, _, rfl, x', y', hx', hy', hmap _ x y x' y' hpx hpy hR⟩

/-- If the good points of the top `β` are unbounded below `ν`, there is an
increasing sequence of good points: `c(0)` is the least good point and `c(n+1)` the
least good point above `c(n)`. -/
theorem chain {W : Code M} (wo : IsWellOrder W) {U : Real M} {β ν bd : Num M}
    (some : ∃ δ, W.lt δ ν ∧ GoodB W U β δ bd)
    (unb : ∀ g, W.lt g ν → ∃ δ, W.lt g δ ∧ W.lt δ ν ∧ GoodB W U β δ bd) :
    ∃ c : Real M, Supply.Func c ∧ (∀ n, ∃ a, Val c n a) ∧ (∀ n a, Val c n a → GoodB W U β a bd) ∧
      ∀ j i a b, below i j → Val c i a → Val c j b → W.lt a b := by
  have inj := fun {a b c d : Num M} (h : pair a b = pair c d) => Z2BM4.DiagramPairing.injective hM h
  let z := Z2BM4.DiagramColumns.zero M
  -- the pairs, ordered by their first coordinate
  obtain ⟨F, hF⟩ := Arith.setOf hM .tt (fun _ => z) (fun _ => W.field) (fun _ => True)
    (fun _ => Iff.rfl)
  obtain ⟨O, hO⟩ := Arith.setOf hM
    (.ex (.ex (.ex (.ex (.and (.eq (.var 4) (pr (pr (.var 3) (.var 2)) (pr (.var 1) (.var 0))))
      (.lt (.var 3) (.var 1)))))))
    (fun _ => z) (fun _ => W.field)
    (fun e => ∃ n δ n' δ', e = pair (pair n δ) (pair n' δ') ∧ below n n') (fun _ => Iff.rfl)
  let A : Code M := ⟨F, O⟩
  have fA : ∀ x, member x A.field := fun x => (hF x).mpr trivial
  have hlt : ∀ x y, A.lt x y ↔ ∃ n δ n' δ', x = pair n δ ∧ y = pair n' δ' ∧ below n n' := by
    intro x y
    show member x F ∧ member y F ∧ member (pair x y) O ↔ _
    rw [hO]
    constructor
    · rintro ⟨-, -, n, δ, n', δ', h, hn⟩
      obtain ⟨rfl, rfl⟩ := inj h
      exact ⟨n, δ, n', δ', rfl, rfl, hn⟩
    · rintro ⟨n, δ, n', δ', rfl, rfl, hn⟩
      exact ⟨fA _, fA _, n, δ, n', δ', rfl, hn⟩
  have minA : Z2BM4.OrdinalChart.Minimum A := by
    rintro P ⟨x, -, hx⟩
    obtain ⟨D, hD⟩ := Arith.setOf hM (.ex (.mem (pr (.var 1) (.var 0)) 0)) (fun _ => z)
      (fun _ => P) (fun n => ∃ δ, member (pair n δ) P) (fun _ => Iff.rfl)
    by_cases hne : ∃ n, member n D
    · obtain ⟨n₀, hn₀, hmin⟩ := Z2BM4.FirstGap.leastNumber hM D hne
      obtain ⟨δ₀, hδ₀⟩ := (hD n₀).mp hn₀
      refine ⟨pair n₀ δ₀, fA _, hδ₀, fun r hr hrP => ?_⟩
      obtain ⟨n, δ, n', δ', rfl, h, hn⟩ := (hlt r _).mp hr
      obtain ⟨rfl, rfl⟩ := inj h
      exact hmin n hn ((hD n).mpr ⟨δ, hrP⟩)
    · refine ⟨x, fA _, hx, fun r hr _ => ?_⟩
      obtain ⟨n, δ, n', δ', rfl, rfl, -⟩ := (hlt r x).mp hr
      exact hne ⟨n', (hD n').mpr ⟨δ', hx⟩⟩
  have transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z := by
    intro x y z hxy hyz
    obtain ⟨n, δ, n', δ', rfl, rfl, h1⟩ := (hlt x y).mp hxy
    obtain ⟨m, ε, m', ε', h, rfl, h2⟩ := (hlt _ z).mp hyz
    obtain ⟨rfl, rfl⟩ := inj h
    exact (hlt _ _).mpr ⟨n, δ, m', ε', rfl, rfl, Z2BM4.DiagramPairing.below_trans hM h1 h2⟩
  have irr : ∀ t, ¬ A.lt t t := by
    intro t ht
    obtain ⟨n, δ, n', δ', rfl, h, hn⟩ := (hlt t t).mp ht
    obtain ⟨rfl, rfl⟩ := inj h
    exact Z2BM4.DiagramPairing.below_irrefl hM n hn
  -- the rule of the chain
  let Q : Num M → Real M → Prop := fun t H => ∃ n δ, t = pair n δ ∧ W.lt δ ν ∧ GoodB W U β δ bd ∧
    ((n = z ∧ ∀ d, W.lt d δ → ¬ GoodB W U β d bd) ∨
     (∃ m δ', n = succ m ∧ member (pair m δ') H ∧ W.lt δ' δ ∧
       ∀ d, W.lt δ' d → W.lt d δ → ¬ GoodB W U β d bd))
  obtain ⟨C, hC⟩ := Arith.recursion hM
    (.ex (.ex (.and (.eq (.var 2) (pr (.var 1) (.var 0)))
      (.and (wltF 1 2 (.var 0) (.var 4))
      (.and (goodBF 3 1 2 (.var 5) (.var 3) (.var 0))
      (.or (.and (.eq (.var 1) .zero)
              (.all (.imp (wltF 1 2 (.var 0) (.var 1)) (.not (goodBF 3 1 2 (.var 6) (.var 4) (.var 0))))))
           (.ex (.ex (.and (.eq (.var 3) (.succ (.var 1)))
             (.and (.mem (pr (.var 1) (.var 0)) 0)
             (.and (wltF 1 2 (.var 0) (.var 2))
               (.all (.imp (wltF 1 2 (.var 1) (.var 0)) (.imp (wltF 1 2 (.var 0) (.var 3))
                 (.not (goodBF 3 1 2 (.var 8) (.var 6) (.var 0)))))))))))))))))
    (push β (push ν (fun _ => bd))) (push W.field (push W.order (fun _ => U))) A minA transA irr Q
    (fun x H => by
      simp only [Fm.holds, holds_wltF, holds_goodBF, Arith.Tm.val, push_zero, push_succ]
      rfl)
    (by
      intro t _ H K hHK
      have key : ∀ m δ' n δ, t = pair n δ → n = succ m →
          (member (pair m δ') H ↔ member (pair m δ') K) := by
        intro m δ' n δ ht hn
        subst ht hn
        exact hHK _ ((hlt _ _).mpr ⟨m, δ', succ m, δ, rfl, rfl,
          (Z2BM4.DiagramColumns.below_succ hM m m).mpr (.inr rfl)⟩)
      constructor
      · rintro ⟨n, δ, ht, h1, h2, h3 | ⟨m, δ', hn, hm, h4, h5⟩⟩
        · exact ⟨n, δ, ht, h1, h2, .inl h3⟩
        · exact ⟨n, δ, ht, h1, h2, .inr ⟨m, δ', hn, (key m δ' n δ ht hn).mp hm, h4, h5⟩⟩
      · rintro ⟨n, δ, ht, h1, h2, h3 | ⟨m, δ', hn, hm, h4, h5⟩⟩
        · exact ⟨n, δ, ht, h1, h2, .inl h3⟩
        · exact ⟨n, δ, ht, h1, h2, .inr ⟨m, δ', hn, (key m δ' n δ ht hn).mpr hm, h4, h5⟩⟩)
  have hQ : ∀ n δ, Val C n δ ↔ W.lt δ ν ∧ GoodB W U β δ bd ∧
      ((n = z ∧ ∀ d, W.lt d δ → ¬ GoodB W U β d bd) ∨
       (∃ m δ', n = succ m ∧ Val C m δ' ∧ W.lt δ' δ ∧
         ∀ d, W.lt δ' d → W.lt d δ → ¬ GoodB W U β d bd)) := by
    intro n δ
    refine (hC _ (fA _)).trans ⟨?_, fun h => ⟨n, δ, rfl, h⟩⟩
    rintro ⟨n', δ', h, rest⟩
    obtain ⟨rfl, rfl⟩ := inj h
    exact rest
  -- the least point of a set of good points
  have least : ∀ g : Num M, (∃ d, W.lt g d ∧ W.lt d ν ∧ GoodB W U β d bd) →
      ∃ d, W.lt g d ∧ W.lt d ν ∧ GoodB W U β d bd ∧ ∀ e, W.lt g e → W.lt e d → ¬ GoodB W U β e bd := by
    intro g ⟨p, hgp, hpν, hp⟩
    obtain ⟨D, hD⟩ := Arith.setOf hM (.and (wltF 1 2 (.var 1) (.var 0)) (goodBF 0 1 2 (.var 3) (.var 2) (.var 0)))
      (push g (push β (fun _ => bd))) (push U (push W.field (fun _ => W.order)))
      (fun d => W.lt g d ∧ GoodB W U β d bd)
      (fun d => by
        simp only [Fm.holds, holds_wltF, holds_goodBF, Arith.Tm.val, push_zero, push_succ])
    obtain ⟨d, fd, hdD, hmin⟩ := wo.minimum D ⟨p, hpν.1, (hD p).mpr ⟨hgp, hp⟩⟩
    obtain ⟨hgd, hd⟩ := (hD d).mp hdD
    have hdν : W.lt d ν := by
      rcases wo.compare d p fd hpν.1 with rfl | h | h
      · exact hpν
      · exact wo.trans h hpν
      · exact (hmin p h ((hD p).mpr ⟨hgp, hp⟩)).elim
    exact ⟨d, hgd, hdν, hd, fun e hge hed he => hmin e hed ((hD e).mpr ⟨hge, he⟩)⟩
  have func : ∀ n δ δ', Val C n δ → Val C n δ' → δ = δ' := by
    refine Arith.induction hM (.all (.all (.imp (.mem (pr (.var 2) (.var 1)) 0)
      (.imp (.mem (pr (.var 2) (.var 0)) 0) (.eq (.var 1) (.var 0))))))
      (fun _ => z) (fun _ => C) _ (fun _ => Iff.rfl) ?_ ?_
    · intro δ δ' h h'
      obtain ⟨hδ, g, ⟨-, hmin⟩ | ⟨m, -, hm, -⟩⟩ := (hQ _ _).mp h
      · obtain ⟨hδ', g', ⟨-, hmin'⟩ | ⟨m, -, hm, -⟩⟩ := (hQ _ _).mp h'
        · rcases wo.compare δ δ' hδ.1 hδ'.1 with e | lt | gt
          · exact e
          · exact (hmin' δ lt g).elim
          · exact (hmin δ' gt g').elim
        · exact absurd hm.symm (Model.succ_ne_zero hM m)
      · exact absurd hm.symm (Model.succ_ne_zero hM m)
    · intro x ih δ δ' h h'
      obtain ⟨hδ, g, ⟨hz, -⟩ | ⟨m, ε, hm, hε, hεδ, hmin⟩⟩ := (hQ _ _).mp h
      · exact absurd hz (Model.succ_ne_zero hM x)
      obtain ⟨hδ', g', ⟨hz, -⟩ | ⟨m', ε', hm', hε', hεδ', hmin'⟩⟩ := (hQ _ _).mp h'
      · exact absurd hz (Model.succ_ne_zero hM x)
      obtain rfl := Model.succ_inj hM hm
      obtain rfl := Model.succ_inj hM hm'
      obtain rfl := ih ε ε' hε hε'
      rcases wo.compare δ δ' hδ.1 hδ'.1 with e | lt | gt
      · exact e
      · exact (hmin' δ hεδ lt g).elim
      · exact (hmin δ' hεδ' gt g').elim
  have total : ∀ n, ∃ δ, Val C n δ := by
    refine Arith.induction hM (.ex (.mem (pr (.var 1) (.var 0)) 0)) (fun _ => z) (fun _ => C) _
      (fun _ => Iff.rfl) ?_ ?_
    · obtain ⟨p, hpν, hp⟩ := some
      obtain ⟨D, hD⟩ := Arith.setOf hM (goodBF 0 1 2 (.var 2) (.var 1) (.var 0))
        (push β (fun _ => bd)) (push U (push W.field (fun _ => W.order))) (fun d => GoodB W U β d bd)
        (fun d => by simp only [holds_goodBF, Arith.Tm.val, push_zero, push_succ])
      obtain ⟨d, fd, hdD, hmin⟩ := wo.minimum D ⟨p, hpν.1, (hD p).mpr hp⟩
      have hdν : W.lt d ν := by
        rcases wo.compare d p fd hpν.1 with rfl | h | h
        · exact hpν
        · exact wo.trans h hpν
        · exact (hmin p h ((hD p).mpr hp)).elim
      exact ⟨d, (hQ _ _).mpr ⟨hdν, (hD d).mp hdD, .inl ⟨rfl, fun e he hg => hmin e he ((hD e).mpr hg)⟩⟩⟩
    · rintro x ⟨δ, hδ⟩
      obtain ⟨hδν, -, -⟩ := (hQ _ _).mp hδ
      obtain ⟨d, hδd, hdν, hd, hmin⟩ := least δ (unb δ hδν)
      exact ⟨d, (hQ _ _).mpr ⟨hdν, hd, .inr ⟨x, δ, rfl, hδ, hδd, hmin⟩⟩⟩
  have inc : ∀ j i a b, below i j → Val C i a → Val C j b → W.lt a b := by
    refine Arith.induction hM (.all (.all (.all (.imp (.lt (.var 2) (.var 3))
      (.imp (.mem (pr (.var 2) (.var 1)) 0) (.imp (.mem (pr (.var 3) (.var 0)) 0)
        (wltF 1 2 (.var 1) (.var 0))))))))
      (fun _ => z) (push C (push W.field (fun _ => W.order))) _ (fun _ => Iff.rfl) ?_ ?_
    · intro i a b hi
      exact absurd hi (Z2BM4.DiagramColumns.below_zero hM i)
    · intro x ih i a b hi ha hb
      obtain ⟨-, -, ⟨hz, -⟩ | ⟨m, δ', hm, hδ', hlt', -⟩⟩ := (hQ _ _).mp hb
      · exact absurd hz (Model.succ_ne_zero hM x)
      obtain rfl := Model.succ_inj hM hm
      rcases (Z2BM4.DiagramColumns.below_succ hM i _).mp hi with hi | rfl
      · exact wo.trans (ih i a δ' hi ha hδ') hlt'
      · obtain rfl := func _ a δ' ha hδ'
        exact hlt'
  exact ⟨C, func, total, fun n a h => ((hQ n a).mp h).2.1, inc⟩

end OneYBounds.Assemble
