import Test262IteratorProposalSteps
import Test262IteratorProposalGroups

/-! Direct calls, including an explicit Function.prototype.call
receiver. Keep the exact number of arguments. We separate outer
method lookup from the later step so observable argument evaluation
can allocate fresh objects in between. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalDirect
open Objects
open IteratorTrace (Memory Cell Response root helperProto)
open IteratorProposalValidation (Argument request)
open IteratorProposal (Method)
open IteratorProposalSteps (eager)
open IteratorProposalCall (beginCall)
open Iteration.Proposal (Plan Verdict Fault validate start scan beginAt)
open GeneratorMeta (V key)

def rangeCtor := IteratorProposal.initial.nodes.length
def rangeProto := rangeCtor + 1

def initial : Memory :=
  let h := IteratorProposal.initial
  let ctor := IteratorPlan.ctorObject rangeProto (some IteratorShape.functionProto)
  let proto : Object := {prototype := some root,properties :=
    [(key "constructor",IteratorPlan.hidden rangeCtor)]}
  {h with nodes := h.nodes ++ [ctor,proto]}

def raise (h : Memory) : V × Memory :=
  let (i,t) := h.allocate {prototype := some rangeProto}
  (.object i,t)

def context (ops : Assignment.Closing.Hooks Cell) : Iteration.Guard.Context Cell :=
  {IteratorInputs.context with hooks := ops,rangeError := raise}

structure Arguments where
  method : Method
  first : Argument
  second : Option Argument
  deriving Repr, Lean.ToExpr

structure Actual where
  first : V
  second : Option V

def Actual.list (a : Actual) : List V := a.first :: a.second.toList

def Actual.args (a : Actual) (m : Method) :=
  request m a.first (a.second.getD .undef)

def eval (a : Arguments) : Option Actual := do
  let x ← a.first.eval
  match a.second with
  | none => return ⟨x,none⟩
  | some b => return ⟨x,some (← b.eval)⟩

def getRecord (ops : Assignment.Closing.Hooks Cell) (h : Memory) (m : Method)
    (self : V) (actual : Actual) (borrow : Bool) :=
  if borrow then beginCall (context ops) h m (self::actual.list)
  else start (context ops) h (actual.args m) self

def lazy (h : Memory) : Response :=
  let (i,t) := h.allocate {prototype := some helperProto}
  (.normal (.object i),Iteration.Helper.phase t .suspendedStart)

def resume (ops : Assignment.Closing.Hooks Cell) (verdict : Verdict) :
    Iteration.Guard.Prepared Cell → Option Response
  | (.normal (_,r),h) =>
    match verdict with
    | .accept (.search v n) => (scan ops r 24 (beginAt (.search v n)) h).bind eager
    | .accept (.chunks _) | .accept (.windows _ _) => some (lazy h)
    | .reject _ => none
  | (.throwValue e,h) => some (.throwValue e,h)
  | (.typeError,h) => some (.typeError,h)

def invoke (ops : Assignment.Closing.Hooks Cell) (h : Memory) (self : V)
    (borrow : Bool) (a : Arguments) : Option Response := do
  let actual ← eval a
  let prepared ← getRecord ops h a.method self actual borrow
  resume ops (validate (actual.args a.method)) prepared

def accepts : Option Fault → Response → Bool
  | none,(.normal _,_) => true
  | some .typeError,(.typeError,_) => true
  | some .rangeError,(.throwValue (.object i),h) =>
    decide ((h.node i).bind Object.prototype = some rangeProto)
  | _,_ => false

end JsProof.Test262.IteratorProposalDirect
