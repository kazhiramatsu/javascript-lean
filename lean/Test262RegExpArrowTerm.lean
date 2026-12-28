import Test262RegExpTemplate
import Test262RegExpCallbackBridge

/-! Arrow parameters use the actual argument list of a functional
replacement. A field read requires an ordinary object and records
its exact receiver. Each interpolation converts only the field's
value, with conversion before evaluating the next interpolation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpClosures (formal)
open RegExpTemplate (text)

abbrev Args := List Objects.Value

inductive Term where
  | arg (index : Nat)
  | field (index : Nat) (name : String)
  deriving Lean.ToExpr

def read (as : Args) (h : World) : Term → Option (Objects.Value × World)
  | .arg n => some (formal as n,h)
  | .field n key => do
    let .object i := formal as n | none
    StringMutation.read h i (PrimitiveHome.key key)

inductive Read (as : Args) (h : World) : Term → Objects.Value → World → Prop where
  | arg : Read as h (.arg k) (formal as k) h
  | field : formal as n = .object i →
      Get getter h i (PrimitiveHome.key key) (.object i) 3 (.normal value,t) →
      Read as h (.field n key) value t

theorem read_iff : read as h term = some (v,t) ↔ Read as h term v t := by
  constructor
  · intro ok
    cases term with
    | arg => cases ok;exact .arg
    | field n k =>
      rw [read] at ok
      split at ok
      next found => exact .field found (StringMutation.read_iff.mp ok)
      next => cases ok
  · intro got
    cases got with
    | arg => rfl
    | field found seen => rw [read,found];exact StringMutation.read_iff.mpr seen

def segment (as : Args) (h : World) (term : Term) : Option (Text × World) := do
  let (v,t) ← read as h term
  let (.normal s,u) ← Strings.toText StringScripts.operations t v | none
  return (s,u)

def Segment (as : Args) (h : World) (term : Term) (s : Text) (u : World) :=
  ∃ v t, Read as h term v t ∧ Strings.Coerced StringScripts.operations t v .string
    StringScripts.operations.codec.asText (.normal s,u)

theorem segmented (ok : segment as h term = some (s,u)) : Segment as h term s u := by
  obtain ⟨⟨v,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,w⟩,converted,last⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | typeError | throwValue => cases last
  | normal => cases last;exact ⟨v,t,read_iff.mp got,Strings.coerce_iff.mp converted⟩

inductive Expression where
  | value (v : Term)
  | pair (first second : Term)
  deriving Lean.ToExpr

def evaluate (as : Args) (h : World) : Expression → Option (Objects.Value × World)
  | .value v => read as h v
  | .pair a b => do
    let (s,t) ← segment as h a
    let (r,w) ← segment as t b
    if Strings.allowed (s ++ r) then return (text (s ++ r),w)
    none

inductive Evaluated (as : Args) (h : World) : Expression → Objects.Value → World → Prop where
  | value : Read as h term v t → Evaluated as h (.value term) v t
  | pair : Segment as h a s t → Segment as t b r w → Text.Representable (s ++ r) →
      Evaluated as h (.pair a b) (text (s ++ r)) w

theorem evaluated (ok : evaluate as h e = some (v,t)) : Evaluated as h e v t := by
  cases e with
  | value => exact .value (read_iff.mp ok)
  | pair =>
    rw [evaluate] at ok
    obtain ⟨⟨s,z⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨r,w⟩,second,last⟩ := Assign.bind_some_iff.mp rest
    dsimp only at last
    split at last
    next valid => cases last;exact .pair (segmented first) (segmented second) (Strings.allowed_iff.mp valid)
    next => cases last

end JsProof.Test262.RegExpArrow
