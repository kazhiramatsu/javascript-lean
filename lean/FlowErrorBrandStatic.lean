import FlowErrorBrandRealm

/-!
The function name and constructibility checks use independent
operations. The attempted construction has to throw TypeError without
changing the heap, after the helper has checked constructibility.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorBrandComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open ErrorRender (text noGetters ownsData)
open ErrorIdentity (V Store Target Subject Check Profile Ready seed ready)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {obj : Objects.Object} {b : Bool} {r : Target} {k : ErrorIdentity.Kind}

open ErrorIdentity (staticFn methodRole)

def name : Code Store Text :=
  fetch (staticFn.own (varKey "name")) fun
    | .data (.primitive (.text s)) false false true => .done s
    | _ => .blocked "missing function name data property"

theorem named {expected : Text} :
    Trace name seed expected seed ↔ ErrorIdentity.Named expected := by
  rw [ErrorIdentity.named_iff]
  have path : Trace name seed (ascii "isError") seed := trace_iff.mpr rfl
  exact ⟨fun run => (unique run path).1,fun eq => eq.symm ▸ path⟩

def construct (role : GeneratorMeta.Role) : Code Store (Objects.Completion V) :=
  if role.constructible then .blocked "constructor outside the selected domain"
  else .done .typeError

theorem construct_eq (role : GeneratorMeta.Role) (w : Store) :
    effect (construct role) w = ErrorIdentity.construct w role := by
  rw [construct,ErrorIdentity.construct]
  cases role.constructible <;> rfl

def ctor (expected : Bool) : Code Store (Objects.Completion V) :=
  insist methodRole.callable <|
    require (methodRole.constructible = expected) (construct methodRole)

theorem ctor_iff : Trace (ctor b) seed .typeError seed ↔ ErrorIdentity.NotConstructor b := by
  rw [ctor,insist,ite_eq_left (show methodRole.callable = true from rfl),
    Trace,Flow.VM.execution_iff,require_iff,runs_iff,construct_eq]
  exact ⟨fun ok => ⟨rfl,ok⟩,And.right⟩

end JsProof.Test262.ErrorBrandComposition
