import Test262IteratorProposalStepsHooks

/-! The command boundary is part of the result. A capture-time error
cannot satisfy an assertion about helper.next, and vice versa. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalSteps
open Objects
open IteratorTrace (Memory Cell Response data helperProto nextFn)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey)
open IteratorPlan (staticRead)
open IteratorProposalValidation (Argument request)
open Iteration.Proposal (Plan Notice scan beginAt validate start)

inductive Expected where
  | throws (err : Error)
  | boolean (b : Bool)
  | ignored
  deriving Repr, Lean.ToExpr

structure Program where
  form : Form
  method : IteratorProposal.Method
  arg : Argument
  deferred : Bool
  claim : Expected
  deriving Repr, Lean.ToExpr

def eager : Outcome Cell Notice → Option Response
  | (.normal .endOfInput,h) => some (.normal (.primitive (.flag false)),h)
  | (.normal .found,h) => some (.normal (.primitive (.flag true)),h)
  | (.normal (.yieldArray _ _),_) => none
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue e,h) => some (.throwValue e,h)

def makeHelper (h : Memory) := h.allocate {prototype := some helperProto}

def delayed (a : Form) (i : ObjectId) (r : Iteration.Record) (p : Plan) (h : Memory) :
    Option Response := do
  let (id,t) := makeHelper h
  guard (decide (staticRead t id nextKey = some (.object nextFn)))
  let (none,ans) ← Iteration.Proposal.Group.resume (machine a i r) 1 t (some (beginAt p)) .next
    | none
  return ans

def continueAt (pr : Program) (i : ObjectId) (p : Plan) :
    Iteration.Guard.Prepared Cell → Option Response
  | (.normal (_,r),h) =>
    match p with
    | .search _ _ =>
      if pr.deferred then none
      else (scan (hooks pr.form i) r 1 (beginAt p) h).bind eager
    | .chunks _ | .windows _ _ => if pr.deferred then delayed pr.form i r p h else none
  | (.typeError,h) => if pr.deferred then none else some (.typeError,h)
  | (.throwValue e,h) => if pr.deferred then none else some (.throwValue e,h)

def execute (pr : Program) : Option Response := do
  let (i,h) ← instanceOfForm pr.form
  guard (decide (staticRead h i (key pr.method.name) = some (.object pr.method.id)))
  let value ← pr.arg.eval
  let args := request pr.method value .undef
  let .accept p := validate args | none
  let opened ← start (context pr.form i) h args (.object i)
  continueAt pr i p opened

def accepts : Expected → Response → Bool
  | .throws .typeError,(.typeError,_) => true
  | .throws .harness,(.throwValue (.object i),h) =>
    decide ((h.node i).bind Object.prototype = some harnessProto)
  | .boolean want,(.normal (.primitive (.flag b)),_) => decide (b = want)
  | .ignored,(.normal _,_) => true
  | _,_ => false

def agrees (pr : Program) (out : Response) :=
  decide ((data out.2).invalid = false ∧ history out.2 = events pr.form.body) && accepts pr.claim out

def check (pr : Program) := (execute pr).any (agrees pr)

end JsProof.Test262.IteratorProposalSteps
