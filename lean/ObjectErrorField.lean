import ObjectStringConversion
import ObjectRules
import ObjectAssign

/-! An ordinary Error.prototype.toString property read and its
immediate conversion. User calls can change any part of the heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ErrorText
open Values (Text)
open Strings (Ops Coerced)

def nameKey : Key := .string [110,97,109,101]
def messageKey : Key := .string [109,101,115,115,97,103,101]
def defaultName : Text := [69,114,114,111,114]

variable {S : Type}

def field (ops : Ops S) (call : Calls S) (h : Heap S) (i : ObjectId)
    (k : Key) (fallback : Text) : Option (Outcome S Text) := do
  let property ← get call h i k (.object i) h.nodes.length
  property.bind fun v t =>
    if v = .undef then some (.normal fallback,t) else Strings.toText ops t v

inductive ReadField (ops : Ops S) (call : Calls S) (h : Heap S) (i : ObjectId)
    (k : Key) (fallback : Text) : Outcome S Text → Prop where
  | typeError : Get call h i k (.object i) h.nodes.length (.typeError,t) →
      ReadField ops call h i k fallback (.typeError,t)
  | thrown : Get call h i k (.object i) h.nodes.length (.throwValue e,t) →
      ReadField ops call h i k fallback (.throwValue e,t)
  | defaultValue : Get call h i k (.object i) h.nodes.length (.normal .undef,t) →
      ReadField ops call h i k fallback (.normal fallback,t)
  | converted : Get call h i k (.object i) h.nodes.length (.normal v,t) →
      v ≠ .undef → Coerced ops t v .string ops.codec.asText out →
      ReadField ops call h i k fallback out

variable {ops : Ops S} {call : Calls S} {h : Heap S} {out : Outcome S Text}

theorem field_iff :
    field ops call h i k fallback = some out ↔ ReadField ops call h i k fallback out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,got,last⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError => cases last; exact .typeError (get_iff.mpr got)
    | throwValue => cases last; exact .thrown (get_iff.mpr got)
    | normal v =>
      change (if v = .undef then some (.normal fallback,t) else Strings.toText ops t v) = _ at last
      split at last
      next eq =>
        cases eq
        cases last
        exact .defaultValue (get_iff.mpr got)
      next ne => exact .converted (get_iff.mpr got) ne (Strings.coerce_iff.mp last)
  · intro read
    cases read with
    | typeError got | thrown got | defaultValue got => rw [field,get_iff.mp got]; rfl
    | converted got ne conv =>
      rw [field,get_iff.mp got]
      dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
      rw [ite_eq_right ne]
      exact Strings.coerce_iff.mpr conv

end JsProof.Objects.ErrorText
