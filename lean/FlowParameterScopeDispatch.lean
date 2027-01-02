import FlowParameterScopeClosure
import FlowAnnexIterationPull
import FlowLinearIsolate
import FlowClassOrdinarySet
import Test262ParameterScopeDispatch

/-!
Method lookup and setter invocation run in the receiver heap. A class
instance path first reads the class prototype. The setter obtains its
call ticket only from the actual setter callback recorded in the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ParameterScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region Closure Chain globals parameters variables)
open Values (Datum)
variable {s t : Store} {name : String} {env : Chain} {r : Region} {v : Datum}
open ParameterScope (Target Member Ticket Ledger arguments heap host key collect Dispatch)
variable {target : Target} {arg : Option Datum} {ticket : Ticket}

abbrev Realm := Objects.Heap Ledger

def receiver (target : Target) : Code Realm Objects.ObjectId :=
  if target.instancePath then
    (AnnexIteration.read collect 1 (key "prototype") (.object 1) 1).bind fun
      | .normal (.object obj) => .done obj
      | _ => .blocked "class prototype unavailable"
  else .done 0

theorem receiver_eq (target : Target) (m : Member) :
    effect (receiver target) (heap target m) = some (0,heap target m) := by
  rw [receiver]
  cases path : target.instancePath with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,sequence,AnnexIteration.read_eq,
      Objects.get_iff.mp (ParameterScope.prototype target m path)]
    rfl

def write (obj : Objects.ObjectId) (x : String) (value : Datum) :=
  Flow.OrdinaryAccess.set (AnnexIteration.fire collect) obj (key x)
    (.primitive value) (.object obj) 1

theorem setter (target : Target) (x : String) (value : Datum) :
    let initial := heap target (.setter x)
    Trace (write 0 x value) initial (.normal true)
      {initial with extra := some ⟨2,.object 0,[.primitive value]⟩} := by
  dsimp only
  rw [Trace,Flow.VM.execution_iff,write,Flow.OrdinaryAccess.set_iff
    (AnnexIteration.models collect),←Objects.set_iff]
  have node : (heap target (.setter x)).node 0 = some (host target (.setter x)) := rfl
  exact ⟨_,.own node (ParameterScope.host_own _ _),.setter⟩

theorem method (target : Target) (x : String) (gen : Bool) :
    let initial := heap target (.method x gen)
    Trace (AnnexIteration.read collect 0 (key x) (.object 0) 1)
      initial (.normal (.object 2)) initial := by
  dsimp only
  rw [AnnexIteration.read_iff]
  have node : (heap target (.method x gen)).node 0 = some (host target (.method x gen)) := rfl
  exact ⟨_,.own node (ParameterScope.host_own _ _),.data⟩

def obtainCall (obj : Objects.ObjectId) (actual : Option Datum) : Member → Code Realm Ticket
  | .method x _ =>
    (AnnexIteration.read collect obj (key x) (.object obj) 1).bind fun
      | .normal (.object fn) => .done ⟨fn,.object obj,arguments actual⟩
      | _ => .blocked "method lookup failed"
  | .setter x => fetch actual fun value =>
    (write obj x value).bind fun
      | .normal true => .read fun h => fetch h.extra .done
      | _ => .blocked "setter not called"

def dispatch (target : Target) (actual : Option Datum) : Code Store Ticket :=
  match target.member with
  | none => .done ⟨2,.undef,arguments actual⟩
  | some m =>
    (isolate (heap target m)
      ((receiver target).bind fun obj => obtainCall obj actual m)).bind fun result =>
      .done result.1

theorem dispatch_eq (target : Target) (actual : Option Datum) (s : Store) :
    effect (dispatch target actual) s =
      (target.ticket actual).map fun item => (item,s) := by
  unfold dispatch Target.ticket
  cases target.member with
  | none => rfl
  | some m =>
    dsimp only
    rw [sequence,isolate_eq,sequence,receiver_eq]
    dsimp only [Bind.bind,Option.bind]
    cases m with
    | method x gen =>
      rw [obtainCall,sequence,trace_iff.mp (method target x gen)]
      rfl
    | setter x =>
      cases actual with
      | none => rfl
      | some value =>
        rw [obtainCall,fetch,sequence,trace_iff.mp (setter target x value)]
        rfl

theorem dispatch_iff : Trace (dispatch target arg) s ticket t ↔
    Dispatch target arg ticket ∧ s = t := by
  rw [on_store (dispatch_eq ..)]
  refine and_congr ⟨ParameterScope.dispatched,?_⟩ Iff.rfl
  intro h
  cases h with
  | direct direct => unfold Target.ticket;rw [direct]
  | method _ same found _ _ | setter _ same found _ _ =>
    cases same
    unfold Target.ticket;rw [found]

end JsProof.Test262.ParameterScopeComposition
