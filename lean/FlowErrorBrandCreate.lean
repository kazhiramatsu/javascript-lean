import FlowErrorBrandRealm

/-!
The caller, foreign realm and derived class have separate prototype
identities. Select the prototype from the actual constructor. For an
AggregateError the empty input list precedes construction and a distinct
copy follows it. The original projection installs final descriptors on
allocation because the empty iteration has no intervening user effects.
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

open ErrorIdentity (before emptyList finalObject prototypeKey)
open ErrorRenderComposition (read read_iff)

def arguments (realm : Target) : ErrorIdentity.Kind → Code Store Unit
  | .aggregate => (place false (emptyList realm)).bind fun _ => .done ()
  | _ => .done ()

theorem arguments_eq (realm : Target) (kind : ErrorIdentity.Kind) (w : Store) :
    effect (arguments realm kind) w = some ((),before w realm kind) := by
  cases kind <;> rfl

def instanceData (realm : Target) (proto : ObjectId) : ErrorIdentity.Kind → Code Store V
  | .aggregate => .read fun w =>
    (place true (finalObject proto (w.nodes.length + 1) .aggregate)).bind fun err =>
      (place false (emptyList realm)).bind fun _ => .done (.object err)
  | kind => (place true (finalObject proto 0 kind)).bind fun j => .done (.object j)

theorem instance_eq (realm : Target) (kind : ErrorIdentity.Kind) (w : Store) :
    effect (instanceData realm (realm.proto kind) kind) (before w realm kind) =
      some (ErrorIdentity.create w realm kind) := by
  cases kind <;> rfl

def create (realm : Target) (kind : ErrorIdentity.Kind) : Code Store V :=
  (arguments realm kind).bind fun _ =>
    (read noGetters (realm.ctor kind) prototypeKey 1).bind fun
      | .object proto => instanceData realm proto kind
      | _ => .blocked "Error prototype must be an object"

theorem create_eq (valid : Ready h) (realm : Target) (kind : ErrorIdentity.Kind) :
    effect (create realm kind) h = some (ErrorIdentity.create h realm kind) := by
  have proto := trace_iff.mp (read_iff.mpr
    ((valid.before realm kind).proto realm kind noGetters))
  rw [create,sequence,arguments_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,proto]
  exact instance_eq ..

theorem create_iff (valid : Ready h) :
    Trace (create r k) h v t ↔ ErrorIdentity.create h r k = (v,t) := by
  rw [Trace,trace_iff,create_eq valid,Option.some.injEq]

theorem built (valid : Ready h) (path : Trace (create r k) h v t) :
    let w := before h r k
    let j := w.nodes.length
    (∀ dispatch, Trace (read dispatch (r.ctor k) prototypeKey 1)
      w (.object (r.proto k)) w) ∧
    (r = .child →
      Objects.Lineage.direct w (r.ctor k) = some (.normal (.object (Target.here.ctor k)),w) ∧
      Objects.Lineage.direct w (r.proto k) = some (.normal (.object (Target.here.proto k)),w)) ∧
    v = .object j ∧ w.node j = none ∧
    t.node j = some (finalObject (r.proto k) (j+1) k) ∧
    Ready t ∧ Trace (brand (.object j)) t true t := by
  have result := ErrorIdentity.built valid r k
  rw [ErrorIdentity.Built,(create_iff valid).mp path] at result
  obtain ⟨reads,child,ref,fresh,after,ok,yes⟩ := result
  exact ⟨fun call => read_iff.mpr (reads call),child,ref,fresh,after,ok,
    brand_iff.mpr ⟨yes,rfl⟩⟩

def subject : Subject → Code Store V
  | .missing => .done .undef
  | .primitive d => .done (.primitive d)
  | .bigInt n _ => .done (.primitive (.big (Int.ofNat n)))
  | .symbol => .done (.symbol 2)
  | .plain realm image =>
    (place false (image.image realm)).bind fun j => .done (.object j)
  | .constructor realm kind => .done (.object (realm.ctor kind))
  | .instanceOf realm kind => create realm kind

theorem subject_eq (valid : Ready h) (x : Subject) :
    effect (subject x) h = some (x.evaluate h) := by
  cases x with
  | instanceOf => exact create_eq valid ..
  | _ => rfl

theorem subject_iff {x : Subject} (valid : Ready h) :
    Trace (subject x) h v t ↔ x.evaluate h = (v,t) := by
  rw [Trace,trace_iff,subject_eq valid,Option.some.injEq]

end JsProof.Test262.ErrorBrandComposition
