import OneYBounds.Theory3
import OneYBounds.Ordinal3
import OneYBounds.Statement
import OneYBounds.Rank
import OneYBounds.Free
import OneYBounds.Reduct
import OneYBounds.Cert
import OneYBounds.Arith
import OneYBounds.ModelArith
import OneYBounds.Code
import OneYBounds.Form
import OneYBounds.Check
import OneYBounds.CheckStd
import OneYBounds.Tree
import OneYBounds.TreeStd
import OneYBounds.ArithFree
import OneYBounds.Decide
import OneYBounds.Order
import OneYBounds.Child
import OneYBounds.Supply
import OneYBounds.SoundForm
import OneYBounds.Sound
import OneYBounds.MinForm
import OneYBounds.Minimum
import OneYBounds.LemmaA
import OneYBounds.Final
import OneYBounds.Recursion
import OneYBounds.Keys
import OneYBounds.Resemble
import OneYBounds.Construct
import OneYBounds.Good
import OneYBounds.Transport
import OneYBounds.Arith3
import OneYBounds.ClassRec
import OneYBounds.CodeForm
import OneYBounds.Top
import OneYBounds.TopIso
import OneYBounds.Val
import OneYBounds.Names
import OneYBounds.Assemble
import OneYBounds.LemmaC
import OneYBounds.Main
import OneYBounds.Layer
import OneYBounds.Weak
import OneYBounds.Plus

/-! Milestone M0 of docs/plan.md: the language, the theories Π²ₖ-CA₀, the ordinal
`pto₃ k`, and the statement `UpperBound` of |1-Y| < |Π²₁-CA₀|. -/

#print axioms OneYBounds.fullModel₃_models
#print axioms OneYBounds.Presentation₃.wellFounded
#print axioms OneYBounds.pto₃_mono
#print axioms OneYBounds.oneYType_lt_pto₃
#print axioms OneYBounds.oneYType_lt_pto₃_of_lt_type
#print axioms OneYBounds.Gen.exists_le_expand
#print axioms OneYBounds.oneYType_lt_type
#print axioms OneYBounds.Free.finiteReflection
#print axioms OneYBounds.Free.step
#print axioms OneYBounds.Reduct.satisfies_formula
#print axioms OneYBounds.Reduct.reduct_models
#print axioms OneYBounds.Reduct.trueIn_minimumPrinciple
#print axioms OneYBounds.Cert.exists_accept
#print axioms OneYBounds.Arith.Fm.read
#print axioms OneYBounds.Arith.least
#print axioms OneYBounds.Model.beta_le
#print axioms OneYBounds.Check.holds_accept
#print axioms OneYBounds.CheckStd.accept_code
#print axioms OneYBounds.Tree.holds_ord
#print axioms OneYBounds.TreeStd.ord_trans
#print axioms OneYBounds.TreeStd.ord_total
#print axioms OneYBounds.Order.arithmetic
#print axioms OneYBounds.Order.transitive
#print axioms OneYBounds.Order.comparable
#print axioms OneYBounds.Order.recursive
#print axioms OneYBounds.Child.lt_type
#print axioms OneYBounds.Sound.sound
#print axioms OneYBounds.Minimum.minimum
#print axioms OneYBounds.LemmaA.minimumSentence_true
#print axioms OneYBounds.LemmaA.minimumPrinciple_true
#print axioms OneYBounds.Final.upperBound
#print axioms OneYBounds.Arith.recursion
#print axioms OneYBounds.Keys.minimum
#print axioms OneYBounds.Resemble.keyRule_local
#print axioms OneYBounds.Construct.exists_data
#print axioms OneYBounds.Construct.holds_of_data
#print axioms OneYBounds.Good.chain_rule
#print axioms OneYBounds.Good.holds_of_good
#print axioms OneYBounds.Good.replace
#print axioms OneYBounds.Good.good_top
#print axioms OneYBounds.Transport.transport
#print axioms OneYBounds.Arith3.classComprehension
#print axioms OneYBounds.ClassRec.exists_fix
#print axioms OneYBounds.CodeForm.exists_enc
#print axioms OneYBounds.Top.exists_top
#print axioms OneYBounds.TopIso.mem_of_topR
#print axioms OneYBounds.Val.exists_val
#print axioms OneYBounds.Val.val_unique
#print axioms OneYBounds.Names.gap
#print axioms OneYBounds.Assemble.chain
#print axioms OneYBounds.Supplied.lemmaC
#print axioms OneYBounds.Supplied.upperBound
#print axioms OneYBounds.upperBound
#print axioms OneYBounds.generated_lt_pto₃
#print axioms OneYBounds.Weak.oneY_lt_pto1Y
#print axioms OneYBounds.Weak.generated_lt_pto1Y
#print axioms OneYBounds.Weak.pto1Y_le_ptoATR
#print axioms OneYBounds.Weak.ptoATR_le_pto₃
#print axioms OneYBounds.Weak.oneY_le_ptoOmega
#print axioms OneYBounds.Weak.ptoOmega_le_pto1Y
#print axioms OneYBounds.Layer.typein_seed_lt_type
#print axioms OneYBounds.Plus.ptoOmega_le_ptoPlus
#print axioms OneYBounds.Plus.oneY_le_ptoPlus
#print axioms OneYBounds.Plus.ptoPlus_le_ptoATR
