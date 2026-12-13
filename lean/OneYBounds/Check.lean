import OneYBounds.Form

/-!
# The certificate checker as a formula

The checker `Cert.Accept` of `Cert` written as formulas of `Arith.Fm` about the
codes of `Code`. Each formula comes with its meaning in a model of `Z2`, as a
predicate on the numbers of the model (`holds_…` lemmas). The predicates read
the codes with `Form.At` and `Form.Len` and decode pairs.

* `factOf x ψ`: `ψ` is the fact stated by the line `x`.
* `known L m ψ`: some line before `m` in the list `L` states `ψ`.
* `start d φ`: `φ` is a hypothesis of the diagram `d`.
-/

namespace OneYBounds.Check

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real below member pair)
open Arith (Tm Fm push)
open Form

/-! ## Terms for codes of terms and facts -/

/-- `gen i`. -/
def genT (i : Tm) : Tm := pr (nm 1) i

/-- The witness term `(2, (I, i))`. -/
def witT (I i : Tm) : Tm := pr (nm 2) (pr I i)

/-- The fact `lt a b`. -/
def ltT (a b : Tm) : Tm := pr (nm 1) (pr a b)

/-- The fact `rel k r p c`. -/
def relT (k r p c : Tm) : Tm := pr (nm 2) (pr k (pr r (pr p c)))

section Values

variable {M : Structure.{0,0,0,0} sig}

/-- `gen i`. -/
def genV (i : Num M) : Num M := pair (numV 1) i

/-- The witness term. -/
def witV (I i : Num M) : Num M := pair (numV 2) (pair I i)

/-- The fact `lt a b`. -/
def ltV (a b : Num M) : Num M := pair (numV 1) (pair a b)

/-- The fact `rel k r p c`. -/
def relV (k r p c : Num M) : Num M := pair (numV 2) (pair k (pair r (pair p c)))

@[simp] theorem val_genT (i : Tm) (ν : Nat → Num M) : (genT i).val ν = genV (i.val ν) := by
  simp [genT, genV, Arith.Tm.val]

@[simp] theorem val_witT (I i : Tm) (ν : Nat → Num M) :
    (witT I i).val ν = witV (I.val ν) (i.val ν) := by
  simp [witT, witV, Arith.Tm.val]

@[simp] theorem val_ltT (a b : Tm) (ν : Nat → Num M) :
    (ltT a b).val ν = ltV (a.val ν) (b.val ν) := by
  simp [ltT, ltV, Arith.Tm.val]

@[simp] theorem val_relT (k r p c : Tm) (ν : Nat → Num M) :
    (relT k r p c).val ν = relV (k.val ν) (r.val ν) (p.val ν) (c.val ν) := by
  simp [relT, relV, Arith.Tm.val]

end Values

/-! ## The fact of a line, and known facts -/

/-- `ψ` is the fact of the line `x`: `hyp φ ↦ φ`, `trans a b c ↦ lt a c`,
`strict k i a b ↦ lt a b`, `weak k s l p c ↦ rel k s p c`, `reflect I φ ↦ φ`. -/
def factOf (x ψ : Tm) : Fm :=
  .or (tag1 1 x (.eq (.var 0) (Tm.liftN 1 ψ)))
  (.or (tag3 2 x (.eq (ltT (.var 2) (.var 0)) (Tm.liftN 3 ψ)))
  (.or (tag4 3 x (.eq (ltT (.var 1) (.var 0)) (Tm.liftN 4 ψ)))
  (.or (tag5 4 x (.eq (relT (.var 4) (.var 3) (.var 1) (.var 0)) (Tm.liftN 5 ψ)))
    (tag2 5 x (.eq (.var 0) (Tm.liftN 2 ψ))))))

/-- Some line `j < m` of the list `L` states `ψ`. -/
def known (L m ψ : Tm) : Fm :=
  .bex m (exAt (Tm.liftN 1 L) (.var 0) (factOf (.var 0) (Tm.liftN 2 ψ)))

/-- `φ` is a hypothesis of the diagram `d = (size, atoms)`: `lt (gen i) (gen j)`
for `i < j < size`, or `rel l (gen r) (gen p) (gen c)` for a valid atom. -/
def start (d φ : Tm) : Fm :=
  dec2 d (.or
    (tag2 1 (Tm.liftN 2 φ)
      (.bex (.var 3) (.bex (.var 0)
        (.and (.eq (.var 3) (genT (.var 0))) (.eq (.var 2) (genT (.var 1)))))))
    (tag4 2 (Tm.liftN 2 φ)
      (someAt (.var 4) (dec4 (.var 0)
        (.and (.lt (.var 2) (.succ (.var 1))) (.and (.lt (.var 1) (.var 0))
          (.and (.lt (.var 0) (.var 12)) (.and (.eq (.var 10) (.var 3))
            (.and (.eq (.var 9) (genT (.var 2)))
              (.and (.eq (.var 8) (genT (.var 1))) (.eq (.var 7) (genT (.var 0)))))))))))))

/-! ## Finite reflection lines -/

/-- The atom `e = (l, r, p, c)` is valid for `size`: `r ≤ p < c < size`. -/
def atomValid (e size : Tm) : Fm :=
  dec4 e (.and (.lt (.var 2) (.succ (.var 1))) (.and (.lt (.var 1) (.var 0))
    (.lt (.var 0) (Tm.liftN 4 size))))

/-- The top atom `d = (l, r, p)` is valid: `r ≤ p < size`, `l ≤ K`, and `r < cut`
when `l = K`. -/
def needValid (d size cut K : Tm) : Fm :=
  dec3 d (.and (.lt (.var 1) (.succ (.var 0))) (.and (.lt (.var 0) (Tm.liftN 3 size))
    (.and (.lt (.var 2) (.succ (Tm.liftN 3 K)))
      (.imp (.eq (.var 2) (Tm.liftN 3 K)) (.lt (.var 1) (Tm.liftN 3 cut))))))

/-- The side conditions of an instance. -/
def side (size al cut K fl nl : Tm) : Fm :=
  .and (.lt cut size) (.and (len fl size)
  (.and (.ball size (exAt (Tm.liftN 1 fl) (.var 0) .tt))
  (.and (allAt al (atomValid (.var 0) (Tm.liftN 3 size)))
    (allAt nl (needValid (.var 0) (Tm.liftN 3 size) (Tm.liftN 3 cut) (Tm.liftN 3 K))))))

/-- The premises of an instance are known before line `m`. -/
def prem (L m size al cut K θ β fl nl : Tm) : Fm :=
  .and (.ball size (.ball (.var 0) (exAt (Tm.liftN 2 fl) (.var 0)
    (exAt (Tm.liftN 3 fl) (.var 2) (known (Tm.liftN 4 L) (Tm.liftN 4 m) (ltT (.var 1) (.var 0)))))))
  (.and (allAt al (dec4 (.var 0) (exAt (Tm.liftN 7 fl) (.var 2) (exAt (Tm.liftN 8 fl) (.var 2)
    (exAt (Tm.liftN 9 fl) (.var 2)
      (known (Tm.liftN 10 L) (Tm.liftN 10 m) (relT (.var 6) (.var 2) (.var 1) (.var 0))))))))
  (.and (.ball size (exAt (Tm.liftN 1 fl) (.var 0)
    (known (Tm.liftN 2 L) (Tm.liftN 2 m) (ltT (.var 0) (Tm.liftN 2 β)))))
  (.and (exAt fl cut (known (Tm.liftN 1 L) (Tm.liftN 1 m)
    (relT (Tm.liftN 1 K) (Tm.liftN 1 θ) (.var 0) (Tm.liftN 1 β))))
  (.and (allAt nl (dec3 (.var 0) (.imp (.eq (.var 2) (Tm.liftN 6 K))
    (exAt (Tm.liftN 6 fl) (.var 1) (known (Tm.liftN 7 L) (Tm.liftN 7 m)
      (ltT (.var 0) (Tm.liftN 7 θ)))))))
    (allAt nl (dec3 (.var 0) (exAt (Tm.liftN 6 fl) (.var 1) (exAt (Tm.liftN 7 fl) (.var 1)
      (known (Tm.liftN 8 L) (Tm.liftN 8 m) (relT (.var 4) (.var 1) (.var 0) (Tm.liftN 8 β)))))))))))

/-- The label `w` of index `i` after reflection: entry `i` of `fl` below `cut`,
the witness term `(2, (I, i))` from `cut` on. -/
def wit (I cut fl i w : Tm) : Fm :=
  .or (.and (.lt i cut) (at_ fl i w)) (.and (.not (.lt i cut)) (.eq w (witT I i)))

/-- `φ` is a conclusion of the instance `I`. -/
def concl (I φ size al cut fl nl : Tm) : Fm :=
  .or (tag2 1 φ (.bex (Tm.liftN 2 size) (.bex (.var 0)
    (.and (wit (Tm.liftN 4 I) (Tm.liftN 4 cut) (Tm.liftN 4 fl) (.var 0) (.var 3))
      (wit (Tm.liftN 4 I) (Tm.liftN 4 cut) (Tm.liftN 4 fl) (.var 1) (.var 2))))))
  (.or (tag4 2 φ (someAt (Tm.liftN 4 al) (dec4 (.var 0)
    (.and (.eq (.var 10) (.var 3))
      (.and (wit (Tm.liftN 11 I) (Tm.liftN 11 cut) (Tm.liftN 11 fl) (.var 2) (.var 9))
        (.and (wit (Tm.liftN 11 I) (Tm.liftN 11 cut) (Tm.liftN 11 fl) (.var 1) (.var 8))
          (wit (Tm.liftN 11 I) (Tm.liftN 11 cut) (Tm.liftN 11 fl) (.var 0) (.var 7))))))))
  (.or (tag2 1 φ (.and (.bex (Tm.liftN 2 size)
      (wit (Tm.liftN 3 I) (Tm.liftN 3 cut) (Tm.liftN 3 fl) (.var 0) (.var 2)))
      (at_ (Tm.liftN 2 fl) (Tm.liftN 2 cut) (.var 0))))
    (tag4 2 φ (.and (someAt (Tm.liftN 4 nl) (dec3 (.var 0)
      (.and (.eq (.var 9) (.var 2))
        (.and (wit (Tm.liftN 10 I) (Tm.liftN 10 cut) (Tm.liftN 10 fl) (.var 1) (.var 8))
          (wit (Tm.liftN 10 I) (Tm.liftN 10 cut) (Tm.liftN 10 fl) (.var 0) (.var 7))))))
      (at_ (Tm.liftN 4 fl) (Tm.liftN 4 cut) (.var 0))))))

/-! ## Lines, lists of lines and steps -/

/-- The line `x` at position `m` of `L` is justified for the start diagram `d`. -/
def just (d L m x : Tm) : Fm :=
  .or (tag1 1 x (start (Tm.liftN 1 d) (.var 0)))
  (.or (tag3 2 x (.and (known (Tm.liftN 3 L) (Tm.liftN 3 m) (ltT (.var 2) (.var 1)))
    (known (Tm.liftN 3 L) (Tm.liftN 3 m) (ltT (.var 1) (.var 0)))))
  (.or (tag4 3 x (known (Tm.liftN 4 L) (Tm.liftN 4 m) (relT (.var 3) (.var 2) (.var 1) (.var 0))))
  (.or (tag5 4 x (.and (known (Tm.liftN 5 L) (Tm.liftN 5 m) (ltT (.var 3) (.var 2)))
    (known (Tm.liftN 5 L) (Tm.liftN 5 m) (relT (.var 4) (.var 2) (.var 1) (.var 0)))))
    (tag2 5 x (dec8 (.var 1)
      (.and (side (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0))
        (.and (prem (Tm.liftN 10 L) (Tm.liftN 10 m) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3)
            (.var 2) (.var 1) (.var 0))
          (concl (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 1) (.var 0)))))))))

/-- Every line of the list `L` is justified by the lines before it. -/
def valid (d L : Tm) : Fm := allAt L (just (Tm.liftN 3 d) (Tm.liftN 3 L) (.var 1) (.var 0))

/-- Some line of the list `L` states `ψ`. -/
def facts (L ψ : Tm) : Fm :=
  exLe L (.and (len (Tm.liftN 1 L) (.var 0)) (known (Tm.liftN 1 L) (.var 0) (Tm.liftN 1 ψ)))

/-- The step checker: `c = (L, lab)`, the lines `L` are valid for `d`, and they
state that the labels `lab` represent `d'` with a last label below the last
generator of `d`. -/
def accept (d d' c : Tm) : Fm :=
  dec2 c (.and (valid (Tm.liftN 2 d) (.var 1))
    (dec2 (Tm.liftN 2 d) (dec2 (Tm.liftN 4 d')
      (.and (.lt .zero (.var 3)) (.and (.lt .zero (.var 1)) (.and (len (.var 4) (.var 1))
      (.and (.ball (.var 1) (.ball (.var 0) (exAt (.var 6) (.var 0) (exAt (.var 7) (.var 2)
        (facts (.var 9) (ltT (.var 1) (.var 0)))))))
      (.and (allAt (.var 0) (dec4 (.var 0) (exAt (.var 11) (.var 2) (exAt (.var 12) (.var 2)
        (exAt (.var 13) (.var 2) (facts (.var 15) (relT (.var 6) (.var 2) (.var 1) (.var 0))))))))
      (.bex (.var 1) (.and (.eq (.succ (.var 0)) (.var 2)) (.bex (.var 4)
        (.and (.eq (.succ (.var 0)) (.var 5))
          (exAt (.var 6) (.var 1) (facts (.var 8) (ltT (.var 0) (genT (.var 1)))))))))))))))))

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- The meaning of `factOf`. -/
def FactOf (x ψ : Num M) : Prop :=
  (∃ φ, x = pair (numV 1) φ ∧ φ = ψ) ∨
  (∃ a b c, x = pair (numV 2) (pair a (pair b c)) ∧ ltV a c = ψ) ∨
  (∃ k i a b, x = pair (numV 3) (pair k (pair i (pair a b))) ∧ ltV a b = ψ) ∨
  (∃ k s l p c, x = pair (numV 4) (pair k (pair s (pair l (pair p c)))) ∧ relV k s p c = ψ) ∨
  (∃ I φ, x = pair (numV 5) (pair I φ) ∧ φ = ψ)

/-- The meaning of `known`. -/
def Known (L m ψ : Num M) : Prop := ∃ j, below j m ∧ ∃ y, At L j y ∧ FactOf y ψ

/-- The meaning of `start`. -/
def Start (d φ : Num M) : Prop :=
  ∃ size al, d = pair size al ∧
    ((∃ a b, φ = ltV a b ∧ ∃ j, below j size ∧ ∃ i, below i j ∧ a = genV i ∧ b = genV j) ∨
     (∃ l a b c, φ = relV l a b c ∧ ∃ n, Len al n ∧ ∃ idx, below idx n ∧ ∃ e, At al idx e ∧
        ∃ l' r p ch, e = pair l' (pair r (pair p ch)) ∧
          below r (Z2BM4.DiagramColumns.succ p) ∧ below p ch ∧ below ch size ∧
          l = l' ∧ a = genV r ∧ b = genV p ∧ c = genV ch))

/-- The meaning of `atomValid`. -/
def AtomValid (e size : Num M) : Prop :=
  ∃ l r p c, e = pair l (pair r (pair p c)) ∧
    below r (Z2BM4.DiagramColumns.succ p) ∧ below p c ∧ below c size

/-- The meaning of `needValid`. -/
def NeedValid (d size cut K : Num M) : Prop :=
  ∃ l r p, d = pair l (pair r p) ∧ below r (Z2BM4.DiagramColumns.succ p) ∧ below p size ∧
    below l (Z2BM4.DiagramColumns.succ K) ∧ (l = K → below r cut)

/-- The meaning of `side`. -/
def Side (size al cut K fl nl : Num M) : Prop :=
  below cut size ∧ Len fl size ∧ (∀ i, below i size → ∃ v, At fl i v) ∧
    (∃ n, Len al n ∧ ∀ i, below i n → ∃ e, At al i e ∧ AtomValid e size) ∧
    (∃ n, Len nl n ∧ ∀ i, below i n → ∃ d, At nl i d ∧ NeedValid d size cut K)

/-- The meaning of `prem`. -/
def Prem (L m size al cut K θ β fl nl : Num M) : Prop :=
  (∀ j, below j size → ∀ i, below i j → ∃ a, At fl i a ∧ ∃ b, At fl j b ∧ Known L m (ltV a b)) ∧
  (∃ n, Len al n ∧ ∀ idx, below idx n → ∃ e, At al idx e ∧ ∃ l r p c,
    e = pair l (pair r (pair p c)) ∧ ∃ fr, At fl r fr ∧ ∃ fp, At fl p fp ∧ ∃ fc, At fl c fc ∧
      Known L m (relV l fr fp fc)) ∧
  (∀ i, below i size → ∃ a, At fl i a ∧ Known L m (ltV a β)) ∧
  (∃ a, At fl cut a ∧ Known L m (relV K θ a β)) ∧
  (∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p, d = pair l (pair r p) ∧
    (l = K → ∃ a, At fl r a ∧ Known L m (ltV a θ))) ∧
  (∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p, d = pair l (pair r p) ∧
    ∃ fr, At fl r fr ∧ ∃ fp, At fl p fp ∧ Known L m (relV l fr fp β))

/-- The meaning of `wit`. -/
def Wit (I cut fl i w : Num M) : Prop :=
  (below i cut ∧ At fl i w) ∨ (¬ below i cut ∧ w = witV I i)

/-- The meaning of `concl`. -/
def Concl (I φ size al cut fl nl : Num M) : Prop :=
  (∃ a b, φ = ltV a b ∧ ∃ j, below j size ∧ ∃ i, below i j ∧ Wit I cut fl i a ∧ Wit I cut fl j b) ∨
  (∃ l a b c, φ = relV l a b c ∧ ∃ n, Len al n ∧ ∃ idx, below idx n ∧ ∃ e, At al idx e ∧
    ∃ l' r p ch, e = pair l' (pair r (pair p ch)) ∧ l = l' ∧
      Wit I cut fl r a ∧ Wit I cut fl p b ∧ Wit I cut fl ch c) ∨
  (∃ a t, φ = ltV a t ∧ (∃ i, below i size ∧ Wit I cut fl i a) ∧ At fl cut t) ∨
  (∃ l a b t, φ = relV l a b t ∧ (∃ n, Len nl n ∧ ∃ idx, below idx n ∧ ∃ d, At nl idx d ∧
    ∃ l' r p, d = pair l' (pair r p) ∧ l = l' ∧ Wit I cut fl r a ∧ Wit I cut fl p b) ∧
    At fl cut t)

/-- The meaning of `just`. -/
def Just (d L m x : Num M) : Prop :=
  (∃ φ, x = pair (numV 1) φ ∧ Start d φ) ∨
  (∃ a b c, x = pair (numV 2) (pair a (pair b c)) ∧ Known L m (ltV a b) ∧ Known L m (ltV b c)) ∨
  (∃ k i a b, x = pair (numV 3) (pair k (pair i (pair a b))) ∧ Known L m (relV k i a b)) ∨
  (∃ k s l p c, x = pair (numV 4) (pair k (pair s (pair l (pair p c)))) ∧
    Known L m (ltV s l) ∧ Known L m (relV k l p c)) ∨
  (∃ I φ, x = pair (numV 5) (pair I φ) ∧ ∃ size al cut K θ β fl nl,
    I = pair size (pair al (pair cut (pair K (pair θ (pair β (pair fl nl)))))) ∧
    Side size al cut K fl nl ∧ Prem L m size al cut K θ β fl nl ∧ Concl I φ size al cut fl nl)

/-- The meaning of `valid`. -/
def Valid (d L : Num M) : Prop := ∃ n, Len L n ∧ ∀ i, below i n → ∃ x, At L i x ∧ Just d L i x

/-- The meaning of `facts`. -/
def Facts (L ψ : Num M) : Prop := ∃ n, Len L n ∧ Known L n ψ

/-- The meaning of `accept`. -/
def Accept (d d' c : Num M) : Prop :=
  ∃ L lab, c = pair L lab ∧ Valid d L ∧ ∃ size al, d = pair size al ∧
    ∃ size' al', d' = pair size' al' ∧
    below (Z2BM4.DiagramColumns.zero M) size ∧ below (Z2BM4.DiagramColumns.zero M) size' ∧
    Len lab size' ∧
    (∀ j, below j size' → ∀ i, below i j → ∃ a, At lab i a ∧ ∃ b, At lab j b ∧
      Facts L (ltV a b)) ∧
    (∃ n, Len al' n ∧ ∀ idx, below idx n → ∃ e, At al' idx e ∧ ∃ l r p c,
      e = pair l (pair r (pair p c)) ∧ ∃ a, At lab r a ∧ ∃ b, At lab p b ∧ ∃ cc, At lab c cc ∧
        Facts L (relV l a b cc)) ∧
    (∃ s1, below s1 size' ∧ Z2BM4.DiagramColumns.succ s1 = size' ∧ ∃ s0, below s0 size ∧
      Z2BM4.DiagramColumns.succ s0 = size ∧ ∃ a, At lab s1 a ∧ Facts L (ltV a (genV s0)))

variable (hM : Theory.Models M Z2)
include hM

theorem holds_factOf (x ψ : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (factOf x ψ).holds ν μ ↔ FactOf (x.val ν) (ψ.val ν) := by
  simp only [factOf, Fm.holds, holds_tag1 hM, holds_tag2 hM, holds_tag3 hM, holds_tag4 hM,
    holds_tag5 hM, Arith.Tm.val, val_ltT, val_relT, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, FactOf, ltV, relV]

theorem holds_known (L m ψ : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (known L m ψ).holds ν μ ↔ Known (L.val ν) (m.val ν) (ψ.val ν) := by
  simp only [known, Fm.holds, holds_exAt hM, holds_factOf hM, Arith.Tm.val,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Known]

theorem holds_start (d φ : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (start d φ).holds ν μ ↔ Start (d.val ν) (φ.val ν) := by
  simp only [start, Fm.holds, holds_dec2 hM, holds_tag2 hM, holds_tag4 hM, holds_someAt hM,
    holds_dec4 hM, Arith.Tm.val, val_genT, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, Start, ltV, relV]

theorem holds_atomValid (e size : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (atomValid e size).holds ν μ ↔ AtomValid (e.val ν) (size.val ν) := by
  simp only [atomValid, Fm.holds, holds_dec4 hM, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, AtomValid]

theorem holds_needValid (d size cut K : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (needValid d size cut K).holds ν μ ↔ NeedValid (d.val ν) (size.val ν) (cut.val ν) (K.val ν) := by
  simp only [needValid, Fm.holds, holds_dec3 hM, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, NeedValid]

theorem holds_side (size al cut K fl nl : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (side size al cut K fl nl).holds ν μ ↔
      Side (size.val ν) (al.val ν) (cut.val ν) (K.val ν) (fl.val ν) (nl.val ν) := by
  simp only [side, Fm.holds, holds_len hM, holds_exAt hM, holds_allAt hM, holds_atomValid hM,
    holds_needValid hM, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero,
    and_true, Side]

theorem holds_prem (L m size al cut K θ β fl nl : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (prem L m size al cut K θ β fl nl).holds ν μ ↔
      Prem (L.val ν) (m.val ν) (size.val ν) (al.val ν) (cut.val ν) (K.val ν) (θ.val ν) (β.val ν)
        (fl.val ν) (nl.val ν) := by
  simp only [prem, Fm.holds, holds_exAt hM, holds_allAt hM, holds_dec3 hM, holds_dec4 hM,
    holds_known hM, val_ltT, val_relT, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, Prem]

theorem holds_wit (I cut fl i w : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (wit I cut fl i w).holds ν μ ↔ Wit (I.val ν) (cut.val ν) (fl.val ν) (i.val ν) (w.val ν) := by
  simp only [wit, Fm.holds, holds_at hM, val_witT, Wit]

theorem holds_concl (I φ size al cut fl nl : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (concl I φ size al cut fl nl).holds ν μ ↔
      Concl (I.val ν) (φ.val ν) (size.val ν) (al.val ν) (cut.val ν) (fl.val ν) (nl.val ν) := by
  simp only [concl, Fm.holds, holds_tag2 hM, holds_tag4 hM, holds_someAt hM, holds_dec3 hM,
    holds_dec4 hM, holds_wit hM, holds_at hM, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, Concl, ltV, relV]

theorem holds_just (d L m x : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (just d L m x).holds ν μ ↔ Just (d.val ν) (L.val ν) (m.val ν) (x.val ν) := by
  simp only [just, Fm.holds, holds_tag1 hM, holds_tag2 hM, holds_tag3 hM, holds_tag4 hM,
    holds_tag5 hM, holds_dec8 hM, holds_start hM, holds_known hM, holds_side hM, holds_prem hM,
    holds_concl hM, val_ltT, val_relT, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, Just]

theorem holds_valid (d L : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (valid d L).holds ν μ ↔ Valid (d.val ν) (L.val ν) := by
  simp only [valid, holds_allAt hM, holds_just hM, Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.push_zero, Arith.push_succ, Valid]

theorem holds_facts (L ψ : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (facts L ψ).holds ν μ ↔ Facts (L.val ν) (ψ.val ν) := by
  simp only [facts, holds_exLe, Fm.holds, holds_len hM, holds_known hM, Arith.Tm.val,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Facts]
  constructor
  · rintro ⟨n, -, h, hk⟩; exact ⟨n, h, hk⟩
  · rintro ⟨n, h, hk⟩; exact ⟨n, bnd hM (le_of_len hM h), h, hk⟩

theorem holds_accept (d d' c : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (accept d d' c).holds ν μ ↔ Accept (d.val ν) (d'.val ν) (c.val ν) := by
  simp only [accept, Fm.holds, holds_dec2 hM, holds_dec4 hM, holds_valid hM, holds_len hM,
    holds_exAt hM, holds_allAt hM, holds_facts hM, val_ltT, val_relT, val_genT, Arith.Tm.val,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, Accept]

end Meaning

end OneYBounds.Check
