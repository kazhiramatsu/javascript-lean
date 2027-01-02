import JModelIteratorAdapterClass
import JModelIteratorObservedWrite
import FlowClassLinearFallback

/-!
A successful source method may return an existing reference, allocate a new iterator result, inspect its receiver, or allocate and throw an Error. Unknown constructors follow the client's invalid path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
open Flow.Linear (onBlocked resume_effect)
abbrev Task := Code Memory (Objects.Completion V)

def invalid : Task := emit IteratorTrace.stuck

def raiseError (label : String) : Task :=
  match IteratorPlan.initial.extra.errors.lookup label with
  | none => invalid
  | some c => onBlocked ((IteratorAdapters.instantiate c false).bind
      fun id => .done (.throwValue (.object id))) invalid

theorem raise_eq (label : String) (h : Memory) :
    effect (raiseError label) h = some (IteratorTrace.raise h label) := by
  rw [raiseError,IteratorTrace.raise]
  cases IteratorPlan.initial.extra.errors.lookup label with
  | none => rfl
  | some c =>
    dsimp only
    rw [onBlocked,effect,resume_effect,sequence,IteratorAdapters.instance_eq']
    rw [show IteratorAdapt.instantiate h c false = IteratorTrace.instanceOf h c from rfl]
    cases IteratorTrace.instanceOf h c with
    | none => rfl
    | some p => cases p; rfl

def allocate (v : ObjectResult) : Task :=
  (FromClient.allocate (IteratorFrom.result v)).bind fun k => .done (.normal (.object k))

def answer (i : ObjectId) (args : List V) : IteratorLive.Reply → Task
  | .plain out => allocate out
  | .parameter done fallback =>
    match IteratorLive.parameter args fallback with
    | .primitive d => allocate ⟨done,d⟩
    | _ => .blocked "expected a primitive argument"
  | .branch yes no =>
    (IteratorProperty.load IteratorTrace.call i closedKey).bind fun
      | .normal v => allocate (if Properties.truthy v then yes else no)
      | _ => .blocked "expected a normal flag read"
  | .raise => raiseError "Error"
  | .captured v => .done (.normal v)

theorem answer_eq (i : ObjectId) (args : List V) (r : IteratorLive.Reply) (h : Memory) :
    effect (answer i args r) h = IteratorLive.answer i h args r := by
  cases r with
  | plain | captured => rfl
  | raise => exact raise_eq "Error" h
  | parameter done fallback =>
    rw [answer,IteratorLive.answer]
    cases IteratorLive.parameter args fallback <;> rfl
  | branch yes no =>
    rw [answer,sequence,IteratorProperty.load_eq,IteratorLive.answer]
    apply continue_eq
    rintro ⟨tag,t⟩
    cases tag <;> rfl

def update (i : ObjectId) : Option Bool → Code Memory Unit
  | none => .done ()
  | some close => IteratorObserved.put i closedKey (on close)

theorem update_eq (i : ObjectId) (flag : Option Bool) (h : Memory) :
    store (update i flag) h = IteratorLive.update i h flag := by
  cases flag with
  | none => rfl
  | some close => exact IteratorObserved.put_eq i closedKey (on close) h

end JsProof.JSCert.Registered.IteratorReplacement
