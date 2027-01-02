import FlowErrorTextConvert
import Test262ErrorCauseInstall

/-!
Install an Error cause in three stages. A negative HasProperty result
skips Get. A failed operation carries its own heap and bypasses every
later stage. An unsupported operation has no successful trace.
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
variable {S : Type} {h t : Heap S} {i j : ObjectId} {v : V} {k : Key}

theorem next_eq {A B : Type} {first : Operation S A} {f : Option (Objects.Outcome S A)}
    {rest : A → Operation S B} {g : A → Heap S → Option (Objects.Outcome S B)}
    (start : effect first h = f)
    (after : ∀ x w, effect (rest x) w = g x w) :
    effect (next first rest) h = Objects.Outcome.after f g := by
  rw [next,sequence,start,Objects.Outcome.after]
  apply continue_eq
  rintro ⟨result,w⟩
  cases result with
  | normal x => exact after x w
  | _ => rfl

def define (i : ObjectId) (k : Key) (v : V) : Operation S Unit := .read fun w =>
  fetch (w.node i) fun o =>
    insist o.extensible <| insist (o.own k).isNone <|
      .write (w.setNode i (o.put k (hidden v))) (.done (.normal ()))

theorem define_eq (i : ObjectId) (k : Key) (v : V) (w : Heap S) :
    effect (define i k v) w = ErrorCause.define i k v w := by
  rw [define,effect,ErrorCause.define]
  apply lookup_eq
  intro o
  rw [test]; apply continue_eq
  intro _
  exact test ..

theorem define_iff {c : Objects.Completion Unit} :
    Trace (define i k v) h c t ↔ ErrorCause.Defined i k v h (c,t) := by
  rw [Trace,trace_iff,define_eq,ErrorCause.define_iff]

structure Ports (S : Type) where
  has : ObjectId → Key → Operation S Bool
  get : ObjectId → Key → Operation S V

structure Models (port : Ports S) (ops : Access S) : Prop where
  has : ∀ i k w, effect (port.has i k) w = ops.has w i k
  get : ∀ i k w, effect (port.get i k) w = ops.get w i k

def inspect (port : Ports S) (i j : ObjectId) : Bool → Operation S Unit
  | false => .done (.normal ())
  | true => next (port.get j causeKey) (define i causeKey)

def install (port : Ports S) (i : ObjectId) : V → Operation S Unit
  | .object j => next (port.has j causeKey) (inspect port i j)
  | _ => .done (.normal ())

variable {port : Ports S} {ops : Access S}

theorem inspect_eq (ok : Models port ops) (i j : ObjectId) (b : Bool) (w : Heap S) :
    effect (inspect port i j b) w = ErrorCause.inspect ops i j b w := by
  cases b with
  | false => rfl
  | true => exact next_eq (ok.get ..) (define_eq i causeKey)

theorem install_eq (ok : Models port ops) (i : ObjectId) (v : V) (w : Heap S) :
    effect (install port i v) w = ErrorCause.install ops w i v := by
  cases v with
  | object j => exact next_eq (ok.has ..) (inspect_eq ok i j)
  | _ => rfl

theorem install_iff {c : Objects.Completion Unit} (ok : Models port ops) :
    Trace (install port i v) h c t ↔ ErrorCause.Installed ops h i v (c,t) := by
  rw [Trace,trace_iff,install_eq ok,ErrorCause.install_iff]

theorem skipped (missing : Trace (port.has j causeKey) h (.normal false) t) :
    Trace (install port i (.object j)) h (.normal ()) t := by
  rw [Trace,trace_iff] at missing
  rw [Trace,trace_iff,install,next,sequence,missing]; rfl

theorem failed {u : Heap S} (yes : Trace (port.has j causeKey) h (.normal true) t)
    (raised : Trace (port.get j causeKey) t (.throwValue v) u) :
    Trace (install port i (.object j)) h (.throwValue v) u := by
  rw [Trace,trace_iff] at yes raised
  rw [Trace,trace_iff,install,next,sequence,yes]
  dsimp only [Bind.bind,Option.bind,Flow.ObjectEffect.continueWith,inspect]
  rw [next,sequence,raised]; rfl

end JsProof.Test262.ErrorCauseComposition
