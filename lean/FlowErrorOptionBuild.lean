import FlowErrorOptionOrdinary
import FlowErrorBrandRealm
import FlowErrorAbruptMessage
import Test262ErrorCauseWitness

/-!
Allocate the arguments, read the constructor prototype and install the
brand, message and cause. The aggregate constructor allocates the copy of
its supplied empty array last. The caller's cause object retains its identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCauseComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCause (V Access causeKey hidden)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (Choice Task Store)
open ErrorIdentity (Ready Target)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff put put_iff)
open GlobalVisibility (ascii)
variable {h t : Store} {i : ObjectId} {v : V} {k : Key} {s : Text}
  {kind : ErrorIdentity.Kind} {obj : Objects.Object} {q : Choice} {m : Option Text}

def prepare : Choice → Code Store V
  | .omitted => .done .undef
  | .empty => (place false ErrorCause.plain).bind fun j => .done (.object j)
  | .supplied value => (place false (ErrorCause.optionObject value)).bind fun j => .done (.object j)

theorem prepared (choice : Choice) (w : Store) :
    Trace (prepare choice) w (choice.prepare w).1 (choice.prepare w).2 := by
  rw [Trace,trace_iff]
  cases choice with
  | omitted => rfl
  | _ => rw [prepare,sequence,ErrorBrandComposition.place_eq]; rfl

def finish (i : ObjectId) : ErrorIdentity.Kind → Code Store Unit
  | .basic _ => .done ()
  | .aggregate => (place false ErrorCause.emptyInput).bind fun j =>
    normal (define i ErrorCause.errorsKey (.object j))
  | .suppressed => .blocked "SuppressedError has no cause options"

theorem finished {other : Objects.Object}
    (done : ErrorCause.Finish h kind i obj t other) :
    Trace (finish i kind) h () t := by
  cases kind with
  | basic => exact done_iff.mpr ⟨rfl,done.1.symm⟩
  | suppressed => exact False.elim done
  | aggregate =>
    rw [finish,bind_iff]
    exact ⟨_,_,place_iff.mpr rfl,normal_iff.mpr (define_iff.mpr done.2.2.1)⟩

def build (k : ErrorIdentity.Kind) (msg : Option Text) (choice : Choice) : Code Store ObjectId :=
  (prepare choice).bind fun arg =>
  (read noGetters (Target.here.ctor k) ErrorIdentity.prototypeKey 1).bind fun
  | .object proto =>
    (place true (ErrorRender.make proto none)).bind fun id =>
    (normal (ErrorAbruptComposition.initMessage (ErrorRender.ops noGetters)
      id (ErrorCause.messageValue msg))).bind fun _ =>
    (normal (install (ordinary noGetters) id arg)).bind fun _ =>
    (finish id k).bind fun _ => .done id
  | _ => .blocked "expected an intrinsic Error prototype"

theorem built (run : ErrorCause.Built h kind m q t i obj) :
    Trace (build kind m q) h i t := by
  obtain ⟨rfl,_,proto,_,_,_,b,c,msg,cause,copy⟩ := run
  rw [build,bind_iff]
  refine ⟨_,_,prepared _ _,bind_iff.mpr ⟨_,_,read_iff.mpr proto,?_⟩⟩
  refine bind_iff.mpr ⟨_,_,place_iff.mpr rfl,?_⟩
  refine then_iff.mpr ⟨b,normal_iff.mpr ?_,then_iff.mpr ⟨c,normal_iff.mpr
    ((install_iff (modeled noGetters)).mpr cause),then_iff.mpr
      ⟨t,finished copy,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩
  rw [Trace,trace_iff,ErrorAbruptComposition.init_eq]
  exact msg

theorem build_iff (ok : Ready h) (args : ErrorCause.Supplied h kind)
    (allowed : ErrorCause.Permitted m) :
    Trace (build kind m q) h i t ↔ ∃ o, ErrorCause.Made h kind m q t i o := by
  constructor
  · intro path
    obtain ⟨_,_,o,made⟩ := ErrorCause.make ok args allowed q
    obtain ⟨rfl,rfl⟩ := unique path (built made.run)
    exact ⟨o,made⟩
  · rintro ⟨_,made⟩; exact built made.run

end JsProof.Test262.ErrorCauseComposition
