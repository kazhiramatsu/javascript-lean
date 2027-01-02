import FlowParameterScopeClosure
import FlowLinearIsolate
import FlowAnnexIterationPull
import Test262TryBindingsCall

/-!
Initialize the global, parameter and local declarations in order.
The argument object has its own x property only when the literal
supplies one. The lexical path uses an environment query and the
property path passes the thrown object to ordinary Get as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryBindingsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryBindings (Program World Origin literal useX noGetter key)
open ParameterScope (Store Region)
open Values (Datum)
open Objects (ObjectId)
variable {p : TryBindings.Program} {h t : World} {origin : Origin} {i : ObjectId} {v : Datum}

def declare (r : Region) : Option Datum → Code Store Unit
  | none => .done ()
  | some x => ParameterScopeComposition.put r "x" (some (.value x))

def prepare (p : TryBindings.Program) : Code Store World :=
  (declare .global p.outer).bind fun _ =>
  (declare .parameter p.parameter).bind fun _ =>
  (declare .parameter p.inner).bind fun _ =>
  .read fun s => .done ⟨[{},literal p.field],s⟩

theorem prepare_iff {s : Store} :
    Trace (prepare p) {} h s ↔ p.heap = h ∧ TryBindings.setup p = s := by
  rw [Trace,trace_iff]
  have built : effect (prepare p) {} = some (p.heap,TryBindings.setup p) := by
    obtain ⟨outer,param,inner,_,_,_⟩ := p
    cases outer <;> cases param <;> cases inner <;> rfl
  rw [built,Option.some.injEq,Prod.mk.injEq]

def access (origin : Origin) (i : ObjectId) : Code World Datum :=
  match origin with
  | .binding => .read fun s =>
    (isolate s.extra (ParameterScopeComposition.invoke useX)).bind fun result => .done result.1
  | .property => (AnnexIteration.read noGetter i key (.object i) 2).bind fun result =>
    match result with
    | .normal (.primitive v) => .done v
    | _ => .blocked "property did not return a primitive"

theorem access_eq (origin : Origin) (i : ObjectId) (h : World) :
    effect (access origin i) h = TryBindings.access origin i h := by
  cases origin with
  | binding =>
    rw [access,effect,sequence,isolate_eq,ParameterScopeComposition.invoke_eq,
      TryBindings.access]
    cases useX.invoke h.extra <;> rfl
  | property =>
    rw [access,sequence,AnnexIteration.read_eq,TryBindings.access]
    cases Objects.get noGetter h i key (.object i) 2 with
    | none => rfl
    | some pair =>
      obtain ⟨result,t⟩ := pair
      cases result with
      | normal x => cases x <;> rfl
      | typeError | throwValue => rfl

end JsProof.Test262.TryBindingsComposition
