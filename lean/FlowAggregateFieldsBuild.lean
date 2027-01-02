import FlowErrorOptionProbe
import Test262AggregateFields

/-!
A custom message allocates the method and its receiver after the source
array. The constructor then obtains its prototype, allocates an Error,
converts and installs the message, tests the omitted options, and creates
its own distinct array. The fragment takes only an empty input array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateFieldsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Values (Text)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff)
open ErrorIdentity (seed Ready)
open ErrorCauseComposition (define define_iff probe probe_iff slot slot_iff)
open ErrorCause (Changed hidden errorsKey)
open AggregateFields (V Message Store Test Copied Expected Field ctor empty)
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii)
variable {h t : Store} {i j : ObjectId} {m : Message} {x : Test}
  {xs ys : List Test} {e : Expected} {k : Field}

open AggregateFields (argArray prepare first callback value beforeCopy allocatedErrors result)
open ErrorCauseComposition (install install_iff ordinary modeled)

def setup (m : Message) : Code Store ObjectId :=
  (place false empty).bind fun source =>
  match m with
  | .custom _ =>
    (place false ErrorCause.plain).bind fun method =>
    (place false (AggregateFields.object method)).bind fun _ => .done source
  | _ => .done source

theorem prepared (m : Message) (h : Store) :
    Trace (setup m) h h.nodes.length (prepare h m) := by
  refine bind_iff.mpr ⟨_,_,place_iff.mpr rfl,?_⟩
  cases m with
  | custom =>
    exact bind_iff.mpr ⟨_,_,place_iff.mpr rfl,bind_iff.mpr
      ⟨_,_,place_iff.mpr rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩
  | _ => exact done_iff.mpr ⟨rfl,rfl⟩

def copy (source receiver : ObjectId) : Code Store Unit :=
  .read fun w =>
  require (w.node source = some empty) <|
    (place false empty).bind fun id =>
    normal (define receiver errorsKey (.object id))

theorem copied (ok : Copied h m) :
    Trace (copy h.nodes.length (AggregateFields.id h m)) (beforeCopy h m) () (result h m) := by
  rw [Trace,Flow.VM.execution_iff,copy,Flow.Runs.read_iff,require_iff]
  exact ⟨ok.began.array,Flow.VM.execution_iff.mp (bind_iff.mpr
    ⟨_,_,place_iff.mpr rfl,normal_iff.mpr (define_iff.mpr ok.defined)⟩)⟩

def build (m : Message) : Code Store ObjectId := .read fun w =>
  (setup m).bind fun source =>
  (read noGetters ctor ErrorIdentity.prototypeKey 1).bind fun
    | .object proto =>
      (place true (ErrorRender.make proto none)).bind fun receiver =>
      (normal (ErrorAbruptComposition.initMessage (callback w m)
        receiver (value w m))).bind fun _ =>
      (normal (install (ordinary noGetters) receiver .undef)).bind fun _ =>
      (copy source receiver).bind fun _ => .done receiver
    | _ => .blocked "missing AggregateError prototype"

theorem built (ok : Copied h m) :
    Trace (build m) h (AggregateFields.id h m) (result h m) := by
  rw [Trace,trace_iff,build,effect,← trace_iff]
  refine bind_iff.mpr ⟨_,_,prepared m h,bind_iff.mpr
    ⟨_,_,read_iff.mpr ok.began.proto,?_⟩⟩
  refine bind_iff.mpr ⟨_,_,place_iff.mpr rfl,then_iff.mpr ⟨_,normal_iff.mpr ?_,
    then_iff.mpr ⟨_,normal_iff.mpr ((install_iff (modeled noGetters)).mpr ok.began.noCause),
      then_iff.mpr ⟨_,copied ok,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩
  rw [Trace,trace_iff,ErrorAbruptComposition.init_eq]
  exact ok.began.converted

theorem build_iff (ok : Ready h) (good : m.good = true) :
    Trace (build m) h i t ↔ i = AggregateFields.id h m ∧ t = result h m :=
  let made := built (AggregateFields.copy ok good)
  ⟨fun path => unique path made,by rintro ⟨rfl,rfl⟩; exact made⟩

end JsProof.Test262.AggregateFieldsComposition
