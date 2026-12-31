import Test262ArgumentsRules
import ObjectCountedLoop

/-! Function-local argument objects, ordinary numeric descriptors, and
captured scalar expectations. No callback or argument object escapes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

structure Edit where
  index : Nat
  value : Nat
  deriving Lean.ToExpr

structure Cycle where
  initial : Nat
  count : Nat
  trigger : Nat
  edit : Edit
  next : Nat
  readIndex : Nat
  deriving Lean.ToExpr

inductive Body where
  | direct (edit : Edit) (readIndex expected : Nat)
  | repeatAt (cycle : Cycle)
  deriving Lean.ToExpr

structure Block where
  name : String
  body : Body
  count : Nat
  first : Nat
  second : Nat
  deriving Lean.ToExpr

abbrev Program := List Block

def nat (n : Nat) : DescriptorScripts.Expr := .scalar (.constant (.whole false n))
def defineAt (e : Edit) : Statement :=
  .act (.evaluate (.apply (.define false) (.name "arguments") (nat e.index)
    (.field .literal (Assignments.ascii "value") (nat e.value))))

def expectAt (i : Nat) (v : DescriptorScripts.Expr) : Statement :=
  .same false (.member (.name "arguments") (nat i)) v

def prefixCode : Body → List Statement
  | .direct e i expected => [defineAt e,expectAt i (nat expected)]
  | .repeatAt c => [.declare "ans" (some (nat c.initial))]

def entry (b : Block) : ArgumentScripts.Program :=
  ⟨[],[.constant (.whole false b.first),.constant (.whole false b.second)],prefixCode b.body⟩

def Cycle.actions (c : Cycle) (i : Nat) :=
  if i = c.trigger then
    [defineAt c.edit,.assign "ans" (nat c.next),expectAt c.readIndex (.name "ans")]
  else [expectAt c.readIndex (.name "ans")]

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases ok

def small (n : Nat) := decide (n ≤ 32)

theorem exact_bound {n} (ok : small n = true) : n ≤ 2^53 :=
  Nat.le_trans (of_decide_eq_true ok) (by decide)

theorem unlinked {strict b s} (start : ArgumentScripts.Entered strict (entry b) s) :
    s.links = [] := by
  obtain ⟨vs,i,h,_,_,rfl⟩ := start
  cases strict <;> rfl

end JsProof.Test262.ArgumentLoopEdit
