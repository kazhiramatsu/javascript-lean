import FlowErrorBagInstance
import FlowClassCreation
import FlowClassOrdinarySet

/-!
Prepare an ordinary Error as a descriptor bag by assignment and
DefineProperty. The second phase enumerates descriptors, invoking
the instrumented getter on its original receiver, then commits to
the destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorReceiverBagComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorReceiverBag (Memory V Events key handler instanceOps origin initial)
open ErrorTextComposition (Operation)
open Objects (Heap ObjectId Key)
open Values (Text)
variable {h t : Memory} {i j : ObjectId} {v : V} {k : Key} {s : Text}
  {p : ErrorReceiverBag.Program}

open Flow.DescriptorEffect (define defineMany)
open Objects.Properties (defineProperty DefinesMany)
variable {dispatch : Objects.Calls Events}

def assign (dispatch : Objects.Calls Events) (k : Key) (v : V) : Code Memory Unit :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire dispatch) 17 k v (.object 17) 4).bind fun
    | .normal true => .done ()
    | _ => .blocked "expected a successful Error field assignment"

theorem assign_eq (dispatch : Objects.Calls Events) (k : Key) (v : V) (w : Memory) :
    store (assign dispatch k v) w = Objects.PlainReceiver.wrote dispatch w 17 k v 4 := by
  rw [assign,store_bind,implementation_eq
    (Flow.OrdinaryAccess.set_iff (AnnexIteration.models dispatch) ..),Objects.PlainReceiver.wrote]
  apply continue_eq
  rintro ⟨status,u⟩
  cases status with
  | normal b => cases b <;> rfl
  | _ => rfl

theorem assign_iff : Trace (assign dispatch k v) h () t ↔
    Objects.Set dispatch h 17 k v (.object 17) 4 (.normal true,t) := by
  rw [Trace,store_trace,assign_eq,Objects.PlainReceiver.wrote_iff]

def setup : Code Memory Unit :=
  (assign ArraySize.inert (key "description") (.object 19)).bind fun _ =>
    (assign ArraySize.inert (key "message") (.object 19)).bind fun _ =>
    assign ArraySize.inert (key "name") (.object 19)

theorem setup_iff : Trace setup (ErrorReceiverBag.start p) () h ↔ ErrorReceiverBag.Prepared p h := by
  rw [setup,then_iff,ErrorReceiverBag.Prepared]
  constructor
  · rintro ⟨d,first,tail⟩
    obtain ⟨m,second,last⟩ := then_iff.mp tail
    exact ⟨d,m,assign_iff.mp first,assign_iff.mp second,assign_iff.mp last⟩
  · rintro ⟨d,m,first,second,last⟩
    exact ⟨d,assign_iff.mpr first,then_iff.mpr ⟨m,assign_iff.mpr second,assign_iff.mpr last⟩⟩

def getter (k : Key) : Operation Events V :=
  define .object (handler 20) (fire 20) 4 (.object 17) k (.object 21)

theorem getter_iff {out : Objects.Completion V} :
    Trace (getter k) h out t ↔
    defineProperty .object (handler 20) h 4 (.object 17) k (.object 21) = some (out,t) := by
  rw [getter,Trace,trace_iff,implementation_eq
    (Flow.DescriptorEffect.define_iff (dispatches 20) ..)]

def copy : Operation Events V := defineMany (handler 20) (fire 20) 4 18 17

theorem copy_iff {out : Objects.Completion V} :
    Trace copy h out t ↔ DefinesMany (handler 20) h 4 18 17 (out,t) :=
  Flow.DescriptorEffect.defined_many (dispatches 20)

end JsProof.Test262.ErrorReceiverBagComposition
