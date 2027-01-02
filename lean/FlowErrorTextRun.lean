import FlowErrorTextConvert

/-!
Error.prototype.toString is generic. Only a normal name conversion
can start the message read. A thrown value is traced to exactly the
field at which its continuation stopped.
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

def finish (op : Ops S) (dispatch : Calls S) (obj : ObjectId) (name : Text) :
    Operation S Objects.Value :=
  next (field op dispatch obj messageKey []) fun msg =>
    let answer := Objects.ErrorText.join name msg
    insist (Objects.Strings.allowed answer) (.done (.normal (.primitive (.text answer))))

theorem finish_eq (op : Ops S) (dispatch : Calls S) (obj : ObjectId) (name : Text) (w : Heap S) :
    effect (finish op dispatch obj name) w = Objects.ErrorText.finish op dispatch w obj name := by
  rw [finish,next,sequence,field_eq,Objects.ErrorText.finish]
  apply continue_eq
  rintro ⟨status,u⟩
  cases status with
  | normal msg => exact test ..
  | _ => rfl

def invoke (op : Ops S) (dispatch : Calls S) : Objects.Value → Operation S Objects.Value
  | .object obj => next (field op dispatch obj nameKey defaultName) (finish op dispatch obj)
  | _ => .done .typeError

theorem invoke_eq (op : Ops S) (dispatch : Calls S) (value : Objects.Value) (w : Heap S) :
    effect (invoke op dispatch value) w = Objects.ErrorText.invoke op dispatch w value := by
  cases value with
  | object obj =>
    rw [invoke,next,sequence,field_eq,Objects.ErrorText.invoke]
    apply continue_eq
    rintro ⟨status,u⟩
    cases status with
    | normal => exact finish_eq ..
    | _ => rfl
  | _ => rfl

theorem invoke_iff {c : Objects.Completion Objects.Value} :
    Trace (invoke ops call v) h c t ↔ Objects.ErrorText.Invoked ops call h v (c,t) := by
  rw [Trace,trace_iff,invoke_eq,Objects.ErrorText.invoke_iff]

theorem result {r : Objects.Value} :
    Trace (invoke ops call v) h (.normal r) t ↔
    ∃ j name u msg, v = .object j ∧
      Trace (field ops call j nameKey defaultName) h (.normal name) u ∧
      Trace (field ops call j messageKey []) u (.normal msg) t ∧
      r = .primitive (.text (Objects.ErrorText.join name msg)) ∧
      Text.Representable (Objects.ErrorText.join name msg) := by
  rw [invoke_iff]
  constructor
  · intro run
    obtain ⟨_,_,_,_,ref,first,last,eq,valid⟩ := Objects.ErrorText.result run
    exact ⟨_,_,_,_,ref,field_iff.mpr first,field_iff.mpr last,eq,valid⟩
  · rintro ⟨_,_,_,_,rfl,first,last,rfl,valid⟩
    exact .normal (field_iff.mp first) (.normal (field_iff.mp last) valid)

theorem raised {e : Objects.Value} :
    Trace (invoke ops call (.object i)) h (.throwValue e) t ↔
    Trace (field ops call i nameKey defaultName) h (.throwValue e) t ∨
    ∃ name u, Trace (field ops call i nameKey defaultName) h (.normal name) u ∧
      Trace (field ops call i messageKey []) u (.throwValue e) t := by
  rw [invoke_iff]
  constructor
  · intro run
    cases run with
    | thrown bad => exact .inl (field_iff.mpr bad)
    | normal first second =>
      cases second with
      | thrown bad => exact .inr ⟨_,_,field_iff.mpr first,field_iff.mpr bad⟩
  · rintro (bad | ⟨_,_,first,bad⟩)
    · exact .thrown (field_iff.mp bad)
    · exact .normal (field_iff.mp first) (.thrown (field_iff.mp bad))

end JsProof.Test262.ErrorTextComposition
