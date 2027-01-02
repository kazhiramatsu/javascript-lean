import FlowClassToPrimitiveExotic
import FlowAnnexIterationPull
import ObjectErrorText

/-!
Read and immediately convert one Error field. The accessor and
ToPrimitive dispatchers are independent. A thrown completion carries
the heap resulting from the operation that raised it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorTextComposition
open Objects (Heap ObjectId Key Calls)
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Strings (Ops)
open Values (Text)
open Flow.Linear
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace)
variable {S : Type} {ops : Ops S} {call : Calls S} {h t : Heap S}
  {i : ObjectId} {v : Objects.Value} {k : Key} {s : Text}

abbrev Operation (S A : Type) := Flow.ObjectEffect.Code S Empty Empty A

def convert (op : Ops S) (value : Objects.Value) : Operation S Text :=
  next (Flow.Coercion.run (Flow.Coercion.methods op.conversion)
    op.toPrimitive (some .string) value) fun primitive =>
      fetch (op.codec.asText primitive) .done

theorem convert_eq (op : Ops S) (value : Objects.Value) (w : Heap S) :
    effect (convert op value) w = Objects.Strings.toText op w value := by
  rw [convert,next,sequence,implementation_eq (Flow.Coercion.run_iff
    (Flow.Coercion.models machine op.conversion) ..),Objects.Strings.toText,
    Objects.Strings.coerce]
  apply continue_eq
  rintro ⟨status,u⟩
  cases status with
  | normal a =>
    dsimp only [Objects.Outcome.bind,Flow.ObjectEffect.continueWith]
    cases op.codec.asText a <;> rfl
  | _ => rfl

theorem convert_iff {r : Objects.Completion Text} :
    Trace (convert ops v) h r t ↔
    Objects.Strings.Coerced ops h v .string ops.codec.asText (r,t) := by
  rw [Trace,trace_iff,convert_eq,Objects.Strings.toText,Objects.Strings.coerce_iff]

def field (op : Ops S) (dispatch : Calls S) (obj : ObjectId) (key : Key) (fallback : Text) :
    Operation S Text := .read fun w =>
  next (AnnexIteration.read dispatch obj key (.object obj) w.nodes.length) fun value =>
    if value = .undef then .done (.normal fallback) else convert op value

theorem field_eq (op : Ops S) (dispatch : Calls S) (obj : ObjectId) (key : Key)
    (fallback : Text) (w : Heap S) :
    effect (field op dispatch obj key fallback) w =
      Objects.ErrorText.field op dispatch w obj key fallback := by
  rw [field,effect,next,sequence,AnnexIteration.read_eq,Objects.ErrorText.field]
  apply continue_eq
  rintro ⟨status,u⟩
  cases status with
  | normal a =>
    dsimp only [Objects.Outcome.bind,Flow.ObjectEffect.continueWith]
    by_cases absent : a = .undef
    · rw [ite_eq_left absent,ite_eq_left absent]; rfl
    · rw [ite_eq_right absent,ite_eq_right absent,convert_eq]
  | _ => rfl

theorem field_iff {r : Objects.Completion Text} :
    Trace (field ops call i k s) h r t ↔
      Objects.ErrorText.ReadField ops call h i k s (r,t) := by
  rw [Trace,trace_iff,field_eq,Objects.ErrorText.field_iff]

end JsProof.Test262.ErrorTextComposition
