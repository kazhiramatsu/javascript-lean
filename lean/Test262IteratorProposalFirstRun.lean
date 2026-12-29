import ObjectIteratorProposalGroupLaws
import Test262IteratorProposalReceiver

/-! GetIteratorDirect caches a primitive next field without calling it.
The eager search fails at the first step. Group helpers are created
successfully and fail on the later next, entering completed state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalFirst
open Objects
open IteratorTrace (Registers Cell Memory root arrayProto helperProto nextFn)
open IteratorInputs (context)
open IteratorProposalValidation (request Argument)
open IteratorPlan (static_get staticRead)
open IteratorProposalCall (bound Bound linked beginCall)
open Keyed.Constructor (nextKey)
open Iteration (Moved Record)
open Iteration.Proposal (Plan validate beginAt Started Visits)
open GeneratorMeta (V key guarded)
open Values (Datum)

structure Program where
  method : IteratorProposal.Method
  field : ArrayScripts.Constant
  size : Argument
  lazy : Bool
  typeError : Bool
  deriving Repr, Lean.ToExpr

def source (d : Datum) : Object :=
  {prototype := some root, properties := [(nextKey,.fresh (.primitive d))]}

def home (d : Datum) : Memory := (IteratorProposal.initial.allocate (source d)).2
def it := IteratorProposal.initial.nodes.length
def record (d : Datum) : Record := ⟨it,.primitive d⟩
def machine (d : Datum) : Iteration.Proposal.Group.Machine Registers := ⟨context.hooks,record d,arrayProto,root⟩
def helper (d : Datum) := (home d).allocate {prototype := some helperProto}

theorem function (m : IteratorProposal.Method) : Bound IteratorProposal.initial m :=
  IteratorProposalCall.initial m

theorem captured {m : IteratorProposal.Method} {arg : V} {plan : Plan} (d : Datum)
    (valid : validate (request m arg .undef) = .accept plan) :
    beginCall context (home d) m [.object it,arg] =
      some (.normal (some plan.limit,record d),home d) ∧
    Started context (home d) (request m arg .undef) (.object it)
      (.normal (some plan.limit,record d),home d) := by
  have linked : bound (home d) m = true := by cases m <;> rfl
  have read : Iteration.Captured context.hooks (home d) it (.normal (record d),home d) :=
    ⟨(.normal (.primitive d),home d),static_get rfl _,rfl⟩
  have opened := Iteration.Proposal.captured valid read
  refine ⟨?_,Iteration.Proposal.start_iff.mp opened⟩
  rw [beginCall,linked]
  exact opened

theorem first_error (h : Memory) (d : Datum) :
    Moved context.hooks true (record d) h (.failed .advance .typeError,h) :=
  .callError (by cases d <;> rfl)

def Triggered (lazy : Bool) (d : Datum) (plan : Plan) :=
  match plan with
  | .search _ _ =>
    lazy = false ∧ Visits context.hooks (record d) (beginAt plan) (home d) (.typeError,home d)
  | .chunks _ | .windows _ _ =>
    let made := helper d
    lazy = true ∧ (home d).node made.1 = none ∧
      Get context.hooks.call made.2 made.1 nextKey (.object made.1) made.2.nodes.length
        (.normal (.object nextFn),made.2) ∧
      Iteration.Proposal.Group.Resumed (machine d) made.2 (some (beginAt plan)) .next
        (none,.typeError,Iteration.Helper.phase made.2 .completed)

def isLazy : Plan → Bool
  | .search _ _ => false
  | _ => true

theorem deferred (d : Datum) (plan : Plan) :
    Iteration.Proposal.Group.Resumed (machine d) (helper d).2 (some (beginAt plan)) .next
      (none,.typeError,Iteration.Helper.phase (helper d).2 .completed) :=
  .first rfl (.observed (.stopped (first_error _ _) rfl) rfl)

theorem triggered (d : Datum) (plan : Plan) : Triggered (isLazy plan) d plan := by
  have linked : Get context.hooks.call (helper d).2 (helper d).1 nextKey
      (.object (helper d).1) (helper d).2.nodes.length (.normal (.object nextFn),(helper d).2) :=
    static_get rfl _
  cases plan with
  | search => exact ⟨rfl,.stopped (first_error _ _) rfl⟩
  | chunks | windows => exact ⟨rfl,(home d).allocate_fresh _,linked,deferred d _⟩

def check (p : Program) := Id.run do
  let some a := p.size.eval | return false
  let .accept plan := validate (request p.method a .undef) | return false
  return p.typeError && decide (p.lazy = isLazy plan)

def Verified (p : Program) :=
  Bound IteratorProposal.initial p.method ∧ p.typeError = true ∧ ∃ a plan,
    p.size.eval = some a ∧ validate (request p.method a .undef) = .accept plan ∧
    beginCall context (home p.field.value) p.method [.object it,a] =
      some (.normal (some plan.limit,record p.field.value),home p.field.value) ∧
    Started context (home p.field.value) (request p.method a .undef) (.object it)
      (.normal (some plan.limit,record p.field.value),home p.field.value) ∧
    Triggered p.lazy p.field.value plan

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ev : p.size.eval with
  | none => rw [ev] at ok; cases ok
  | some a =>
    rw [ev] at ok
    dsimp only at ok
    cases val : validate (request p.method a .undef) with
    | reject => rw [val] at ok; cases ok
    | accept plan =>
      rw [val] at ok
      have ok' : (p.typeError && decide (p.lazy = isLazy plan)) = true := ok
      have ⟨err,same⟩ := Bool.and_eq_true_iff.mp ok'
      have observed := captured p.field.value val
      refine ⟨function _,err,a,plan,ev,val,observed.1,observed.2,?_⟩
      rw [of_decide_eq_true same]
      exact triggered _ _

end JsProof.Test262.IteratorProposalFirst
