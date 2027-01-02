import FlowAnnexIterationPull
import FlowClassOrdinaryBuild
import FlowTypedCtorProtoLookup
import FlowLinearIsolate
import Test262GlobalConstructor

/-!
The isConstructor helper uses a private six-node heap. It checks the
ordinary target and the candidate as newTarget before touching the
empty argument array. Only the former is constructed. Reading the
candidate's prototype supplies the fresh receiver's prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
abbrev Builtin := GlobalConstructor.Kind
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

open GlobalConstructor (initial target candidate arrayId enabled noCalls realmOps after)
open Flow.ObjectEffect (next)

abbrev Trial := Code Store (Objects.Completion V)

def construct : Trial :=
  next (Flow.ConstructorLookup.read (AnnexIteration.fire noCalls)
      realmOps candidate Objects.ConstructorRealm.Realm.objectPrototype) fun proto =>
    (Flow.OrdinaryAccess.fresh (Objects.ConstructorRealm.instanceObject proto)).bind fun id =>
      .done (.normal (.object id))

def provide : Trial := .read fun h =>
  next (AnnexIteration.read noCalls arrayId Objects.Assign.lengthKey (.object arrayId) h.nodes.length)
    fun value => match value with
    | .primitive (.number length) =>
      require (Objects.ArraySearch.toLength (Objects.ArraySearch.truncate length) = 0) construct
    | _ => .blocked "invalid helper arguments"

def probe (can : Bool) : Trial := .read fun h =>
  if enabled can h target then
    if enabled can h candidate then provide else .done .typeError
  else .done .typeError

theorem built : Trace construct (initial true) (.normal (.object 6)) after := by
  unfold construct next
  rw [bind_iff]
  refine ⟨.normal GlobalConstructor.proto,initial true,?_,trace_iff.mpr rfl⟩
  exact (Flow.ConstructorLookup.direct (AnnexIteration.models noCalls)).mpr
    (Objects.ConstructorRealm.read_iff.mp rfl)

theorem provided : Trace provide (initial true) (.normal (.object 6)) after := by
  rw [Trace,trace_iff,provide,effect,next,sequence,AnnexIteration.read_eq]
  exact trace_iff.mp built

theorem invalid : Trace (probe false) (initial false) .typeError (initial false) :=
  trace_iff.mpr rfl

theorem probe_eq (can) : effect (probe can) (initial can) = GlobalConstructor.probe can := by
  cases can
  · rw [GlobalConstructor.probe,GlobalConstructor.invalid]; exact trace_iff.mp invalid
  · rw [GlobalConstructor.normal,probe,effect]
    change effect provide (initial true) = _
    exact trace_iff.mp provided

def helper (can : Bool) : Code Nat Bool :=
  (isolate (initial can) (probe can)).bind fun
  | (.normal _,_) => .done true
  | (.typeError,_) => .done false
  | _ => .blocked "unexpected helper throw"

theorem helper_eq (can n) :
    effect (helper can) n = (GlobalConstructor.helper can).map fun b => (b,n) := by
  rw [helper,sequence,isolate_eq,probe_eq,GlobalConstructor.helper]
  rcases GlobalConstructor.probe can with _|⟨result,t⟩
  · rfl
  · cases result <;> rfl

theorem reflects {can b : Bool} :
    Trace (helper can) n b m ↔ can = b ∧ n = m := by
  rw [Trace,trace_iff,helper_eq,GlobalConstructor.reflects,Option.map_some,
    Option.some.injEq,Prod.mk.injEq]

end JsProof.Test262.GlobalConstructorComposition
