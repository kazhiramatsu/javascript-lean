import JModelConstructMethod

/-!
The next atom is read before the left operand is converted. The next
addition sees any intervening writes to global bindings. Parameter
references instead use the local map fixed at entry to the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.FunctionMaker
open Test262 Test262.DynamicFunction
open Objects.DynamicFunction (Ordered Prepared separate)
open OrderedActions (chain)
open Flow (Runs)
open Flow.Linear (effect machine fetch fetching insist insisting)
variable {s t u z : Trace} {a b v : Item} {e y : Scalar} {m : Method} {x : String}
  {args : List Argument} {builder : Builder} {r : Creation} {f : DynamicFunction.Code}
  {actuals : List Item} {out : Returned} {src : Objects.DynamicFunction.Source}

variable {lookup : Trace → Environment} {atoms : List Atom} {arg : Argument}

def add (a b : Item) : RunResult Item :=
  chain (primitive a) fun left =>
    chain (primitive b) fun right =>
      fetch (plus left right) fun sum => .done (.ok (.primitive sum))

theorem addition_eq (a b : Item) (s : Trace) :
    effect (add a b) s = addition s a b := by
  rw [add,chain,Flow.Linear.sequence,converted,addition]
  apply ModuleLogic.transition rfl
  rintro ⟨result,t⟩
  cases result with
  | abrupt => rfl
  | ok left =>
    dsimp only
    rw [chain,Flow.Linear.sequence,converted]
    apply ModuleLogic.transition rfl
    rintro ⟨right,u⟩
    cases right with
    | abrupt => rfl
    | ok val =>
      dsimp only
      rw [Flow.Linear.lookup]
      rfl

def fold (lookup : Trace → Environment) : List Atom → Item → RunResult Item
  | [],a => .done (.ok a)
  | next::rest,a => .read fun s =>
    fetch (next.read (lookup s)) fun right => chain (add a right) (fold lookup rest)

theorem combined (lookup : Trace → Environment) (atoms : List Atom) (a : Item) (s : Trace) :
    effect (fold lookup atoms a) s = combine lookup s a atoms := by
  induction atoms generalizing a s with
  | nil => rfl
  | cons x xs ih =>
    rw [fold,effect,Flow.Linear.lookup,combine]
    apply ModuleLogic.transition rfl
    intro b
    rw [chain,Flow.Linear.sequence,addition_eq]
    apply ModuleLogic.transition rfl
    rintro ⟨out,t⟩
    cases out with
    | abrupt => rfl
    | ok v => exact ih v t

def eval (arg : Argument) : RunResult Item :=
  .read fun s => fetch (arg.first.read s.bindings) (fold Trace.bindings arg.rest)

theorem eval_eq : OrderedActions.Implements eval argument := by
  intro arg s
  rw [eval,effect,Flow.Linear.lookup,argument]
  apply ModuleLogic.transition rfl
  exact fun a => combined _ _ a s

theorem read_before_convert {old : Item} (present : s.bindings.lookup x = some old)
    (rest : List Atom) (err : Scalar) :
    Runs machine (eval ⟨.constant (.custom (.raise err)),.name x::rest⟩) s
      (.abrupt err) {s with calls := .raise err::s.calls} := by
  rw [Flow.Linear.runs_iff,eval_eq]
  exact first_effect present rest

theorem missing_before_throw (absent : s.bindings.lookup x = none) (rest : List Atom) :
    effect (eval ⟨.constant (.custom (.raise e)),.name x::rest⟩) s = none := by
  change effect (fetch (s.bindings.lookup x) (fun right =>
    chain (add (.custom (.raise e)) right) (fold Trace.bindings rest))) s = none
  rw [absent]
  rfl

end JsProof.JSCert.Registered.FunctionMaker
