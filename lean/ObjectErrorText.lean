import ObjectErrorField

/-! ECMA-262 (2025) §20.5.3.4. Error.prototype.toString is generic.
Read and coerce name first. Only a normal completion may proceed
to message. A result exceeding the text bound remains unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ErrorText
open Values (Text)
open Strings (Ops allowed allowed_iff)

def join : Text → Text → Text
  | [],msg => msg
  | name,[] => name
  | name,msg => name ++ [58,32] ++ msg

variable {S : Type}

def finish (ops : Ops S) (call : Calls S) (h : Heap S) (i : ObjectId)
    (name : Text) : Option (Outcome S Value) := do
  let message ← field ops call h i messageKey []
  message.bind fun s t => do
    let result := join name s
    guard (allowed result)
    return (.normal (.primitive (.text result)),t)

inductive Finished (ops : Ops S) (call : Calls S) (h : Heap S) (i : ObjectId)
    (name : Text) : Outcome S Value → Prop where
  | typeError : ReadField ops call h i messageKey [] (.typeError,t) →
      Finished ops call h i name (.typeError,t)
  | thrown : ReadField ops call h i messageKey [] (.throwValue e,t) →
      Finished ops call h i name (.throwValue e,t)
  | normal : ReadField ops call h i messageKey [] (.normal msg,t) →
      Text.Representable (join name msg) →
      Finished ops call h i name (.normal (.primitive (.text (join name msg))),t)

def invoke (ops : Ops S) (call : Calls S) (h : Heap S) : Value → Option (Outcome S Value)
  | .object i => do
    let name ← field ops call h i nameKey defaultName
    name.bind fun s t => finish ops call t i s
  | _ => some (.typeError,h)

inductive Invoked (ops : Ops S) (call : Calls S) (h : Heap S) :
    Value → Outcome S Value → Prop where
  | primitive : Invoked ops call h (.primitive d) (.typeError,h)
  | symbol : Invoked ops call h (.symbol i) (.typeError,h)
  | typeError : ReadField ops call h i nameKey defaultName (.typeError,t) →
      Invoked ops call h (.object i) (.typeError,t)
  | thrown : ReadField ops call h i nameKey defaultName (.throwValue e,t) →
      Invoked ops call h (.object i) (.throwValue e,t)
  | normal : ReadField ops call h i nameKey defaultName (.normal name,t) →
      Finished ops call t i name out → Invoked ops call h (.object i) out

variable {ops : Ops S} {call : Calls S} {h t : Heap S} {out : Outcome S Value}

theorem finish_iff :
    finish ops call h i name = some out ↔ Finished ops call h i name out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,msg,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError => cases rest; exact .typeError (field_iff.mp msg)
    | throwValue => cases rest; exact .thrown (field_iff.mp msg)
    | normal s =>
      dsimp only [Outcome.bind] at rest
      cases yes : allowed (join name s) <;> rw [yes] at rest <;> cases rest
      exact .normal (field_iff.mp msg) (allowed_iff.mp yes)
  · intro proof
    cases proof with
    | typeError msg | thrown msg => rw [finish,field_iff.mpr msg];rfl
    | normal msg valid =>
      rw [finish,field_iff.mpr msg]
      dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
      rw [allowed_iff.mpr valid]
      rfl

theorem invoke_iff : invoke ops call h x = some out ↔ Invoked ops call h x out := by
  constructor
  · intro ok
    cases x with
    | primitive => cases ok;exact .primitive
    | symbol => cases ok;exact .symbol
    | object i =>
      rw [invoke] at ok
      obtain ⟨⟨c,t⟩,name,rest⟩ := Assign.bind_some_iff.mp ok
      cases c with
      | typeError => cases rest; exact .typeError (field_iff.mp name)
      | throwValue => cases rest; exact .thrown (field_iff.mp name)
      | normal s => exact .normal (field_iff.mp name) (finish_iff.mp rest)
  · intro proof
    cases proof with
    | primitive | symbol => rfl
    | typeError got | thrown got => rw [invoke,field_iff.mpr got];rfl
    | normal got result => rw [invoke,field_iff.mpr got];exact finish_iff.mpr result

theorem result (ok : Invoked ops call h x (.normal v,t)) :
    ∃ i name u msg, x = .object i ∧ ReadField ops call h i nameKey defaultName (.normal name,u) ∧
      ReadField ops call u i messageKey [] (.normal msg,t) ∧
      v = .primitive (.text (join name msg)) ∧ Text.Representable (join name msg) := by
  cases ok with
  | normal first rest =>
    cases rest with
    | normal second valid => exact ⟨_,_,_,_,rfl,first,second,rfl,valid⟩

theorem before_message (failed : ReadField ops call h i nameKey defaultName (.throwValue e,t)) :
    invoke ops call h (.object i) = some (.throwValue e,t) :=
  invoke_iff.mpr (.thrown failed)

end JsProof.Objects.ErrorText
