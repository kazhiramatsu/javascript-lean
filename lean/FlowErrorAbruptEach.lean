import FlowErrorAbruptSequence
import FlowClassStringCreationDispatch

/-!
Evaluate the diagnostic string before calling the method. Direct
String(Symbol()) is valid here even though ToString on a symbol would
throw. The six receiver checks share one unchanged store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorAbruptComposition
open Flow.Linear
open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey)
open Objects.Conversion (toStringKey)
open ErrorRender (ops text)
open ErrorAbrupt (V Store quiet initial Field Bad Site Request Check)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {status : Objects.Completion V} {req : Request} {check : Check}

open ErrorAbrupt (Primitive diagnosticOps receivers)
open Objects.Strings.Creation (Input)

def message (p : Primitive) : ErrorTextComposition.Operation Unit Text :=
  next (Flow.UnicodeSchedule.stringify (Flow.Coercion.methods diagnosticOps.conversion)
    diagnosticOps false (.supplied p.value none)) fun msg =>
    .done (.normal (ascii "Error.prototype.toString.call(" ++ msg ++ ascii ")"))

theorem message_eq (p : Primitive) (w : Store) :
    effect (message p) w = p.message w := by
  rw [message,next,sequence,Flow.UnicodeSchedule.stringify_effect
    (Flow.Coercion.models machine diagnosticOps.conversion),Primitive.message]
  apply continue_eq
  rintro ⟨status,u⟩
  cases status <;> rfl

def refuse (dispatch : Objects.Calls Unit) (p : Primitive) : Code Store Unit :=
  (message p).bind fun
    | .normal diagnostic =>
      require (diagnostic = ascii "Error.prototype.toString.call(" ++ p.shown ++ ascii ")") <|
      (ErrorTextComposition.invoke (ops dispatch) dispatch p.value).bind fun
        | .typeError => .done ()
        | _ => .blocked "primitive receiver did not throw TypeError"
    | _ => .blocked "unexpected failure while rendering the diagnostic"

theorem refused (dispatch : Objects.Calls Unit) (p : Primitive) (w : Store) :
    Trace (refuse dispatch p) w () w := by
  obtain ⟨_,written,reject⟩ := ErrorAbrupt.primitive p w
  rw [Trace,trace_iff,refuse,sequence,message_eq,written]
  dsimp only [Bind.bind,Option.bind]
  rw [require,ite_eq_left rfl,sequence,ErrorTextComposition.invoke_eq,reject]
  rfl

def each (dispatch : Objects.Calls Unit) := Flow.Series.compile (refuse dispatch)

theorem all_receivers (dispatch : Objects.Calls Unit) (ps : List Primitive) (w : Store) :
    Trace (each dispatch ps) w () w := by
  induction ps with
  | nil => exact done_iff.mpr ⟨rfl,rfl⟩
  | cons p _ ih => exact then_iff.mpr ⟨_,refused dispatch p w,ih⟩

theorem each_iff {dispatch : Objects.Calls Unit} {ps : List Primitive} :
    Trace (each dispatch ps) h () t ↔ h = t := by
  constructor
  · exact fun path => (unique (all_receivers _ _ _) path).2
  · rintro rfl; exact all_receivers ..

end JsProof.Test262.ErrorAbruptComposition
