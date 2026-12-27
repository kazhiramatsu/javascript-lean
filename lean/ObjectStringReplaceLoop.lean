import ObjectStringReplaceCall

/-! Evaluate every planned position once, in ascending order. Generated
text is appended literally and never becomes part of the search string
or a GetSubstitution template. Each intermediate result is checked
against the representable string domain. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Functional
open Values (Text)

structure Trace (S : Type) where
  result : Completion Text
  heap : Heap S
  attempted : List Nat

def Job.add (j : Job) (pre : Text) (cursor i : Nat) (replacement : Text) :=
  pre ++ Replacement.gap j.subject cursor i ++ replacement

variable {S : Type}
def Trace.record (i : Nat) (t : Trace S) := {t with attempted := i :: t.attempted}

def build (ops : Ops S) (j : Job) :
    Heap S → Text → Nat → List Nat → Option (Trace S)
  | h,pre,cursor,[] =>
    let last := pre ++ j.subject.drop cursor
    if allowed last then some ⟨.normal last,h,[]⟩ else none
  | h,pre,cursor,i :: rest => do
    let (result,t) ← applyAt ops j h i
    match result with
    | .typeError => return ⟨.typeError,t,[i]⟩
    | .throwValue e => return ⟨.throwValue e,t,[i]⟩
    | .normal text =>
      let acc := j.add pre cursor i text
      if allowed acc then
        (build ops j t acc (i+j.search.length) rest).map (Trace.record i)
      else none

inductive Built (ops : Ops S) (j : Job) :
    Heap S → Text → Nat → List Nat → Trace S → Prop
  | done : Text.Representable (pre ++ j.subject.drop cursor) →
      Built ops j h pre cursor [] ⟨.normal (pre ++ j.subject.drop cursor),h,[]⟩
  | invalid : Applied ops j h i (.typeError,t) →
      Built ops j h pre cursor (i :: rest) ⟨.typeError,t,[i]⟩
  | thrown : Applied ops j h i (.throwValue e,t) →
      Built ops j h pre cursor (i :: rest) ⟨.throwValue e,t,[i]⟩
  | step : Applied ops j h i (.normal text,t) →
      Text.Representable (j.add pre cursor i text) →
      Built ops j t (j.add pre cursor i text) (i+j.search.length) rest tail →
      Built ops j h pre cursor (i :: rest) (tail.record i)

variable {ops : Ops S} {j : Job} {h : Heap S} {pre : Text}
  {cursor : Nat} {is : List Nat} {out : Trace S}

theorem built (ok : build ops j h pre cursor is = some out) : Built ops j h pre cursor is out := by
  induction is generalizing h pre cursor out with
  | nil =>
    rw [build] at ok
    dsimp only at ok
    split at ok
    next valid => cases ok; exact .done (allowed_iff.mp valid)
    next => cases ok
  | cons i rest ih =>
    obtain ⟨⟨result,t⟩,applied,tail⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases tail; exact .invalid (apply_iff.mp applied)
    | throwValue => cases tail; exact .thrown (apply_iff.mp applied)
    | normal text =>
      dsimp only at tail
      split at tail
      next valid =>
        obtain ⟨_,done,rfl⟩ := Assign.map_some tail
        exact .step (apply_iff.mp applied) (allowed_iff.mp valid) (ih done)
      next => cases tail

theorem Built.exact (ok : Built ops j h pre cursor is out) :
    build ops j h pre cursor is = some out := by
  induction ok with
  | done valid => rw [build]; exact ite_eq_left (allowed_iff.mpr valid)
  | invalid applied | thrown applied => rw [build,apply_iff.mpr applied]; rfl
  | step applied valid _ ih =>
    rw [build,apply_iff.mpr applied]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left (allowed_iff.mpr valid),ih]
    rfl

theorem build_iff : build ops j h pre cursor is = some out ↔ Built ops j h pre cursor is out :=
  ⟨built,Built.exact⟩

end JsProof.Objects.Strings.Functional
