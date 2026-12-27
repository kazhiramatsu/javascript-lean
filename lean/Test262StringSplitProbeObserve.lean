import Test262StringSplitProbeArguments
import ObjectIsArray

/-! Array.isArray uses the brand acquired at ArrayCreate. Sampled
observations require actual indexed [[Get]] operations, including at
missing indices. A reference expression can call the original receiver's
toString. Calls and subsequent reads consume the resulting heap in order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplitProbe
open Objects
open Values (Datum Text)
open StringScripts (World State)
open StringSplit (Created Lookup looked stable)

def marked (i : ObjectId) (before : List ObjectId) : Arrays.Brands State where
  array _ j := decide (j = i) || before.contains j
  proxy _ _ := .ordinary

theorem branded (ok : Created h xs i t) (before : List ObjectId) :
    Arrays.Classifies (marked i before) t (.object i) (.normal true) := by
  obtain ⟨_,node,_⟩ := StringSplit.unchanged ok
  apply Arrays.Classifies.array node
  change (decide (i = i) || before.contains i) = true
  rw [decide_eq_true rfl]
  rfl

inductive Element where
  | literal (d : Datum)
  | subject
  | asText
  deriving Repr, Lean.ToExpr

def Element.eval (h : World) (r : Objects.Value) : Element → Option (Datum × World)
  | .literal d => some (d,h)
  | .subject => match r with
    | .primitive (.text s) => some (.text s,h)
    | _ => none
  | .asText => do
    let (.normal f,t) ← StringSplit.lookup h r Conversion.toStringKey | none
    let (.normal (.primitive (.text s)),u) ← StringCalls.call t f r [] | none
    return (.text s,u)

inductive Expected (h : World) : Objects.Value → Element → Datum → World → Prop where
  | literal : Expected h r (.literal d) d h
  | subject : Expected h (.primitive (.text s)) .subject (.text s) h
  | asText : Lookup h Conversion.toStringKey f r h →
      StringCalls.call h f r [] = some (.normal (.primitive (.text s)),u) →
      Expected h r .asText (.text s) u

theorem expected (ok : Element.eval h r e = some (d,u)) : Expected h r e d u := by
  cases e with
  | literal => cases ok; exact .literal
  | subject =>
    cases r with
    | primitive x => cases x <;> cases ok; exact .subject
    | _ => cases ok
  | asText =>
    obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next f t =>
      have prop := looked read
      cases stable prop
      obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next => cases rest; exact .asText prop call
      next => cases rest
    next => cases rest

abbrev Samples := List (Nat × Element)

def inspect (r : Objects.Value) (i : ObjectId) : Samples → World → Option World
  | [], h => some h
  | (k,e) :: rest, h => do
    let (.normal x,t) ← StringSplit.lookup h (.object i) (Assign.indexKey k) | none
    let (d,u) ← e.eval t r
    if k < Arrays.maxLength ∧ x = .primitive d then inspect r i rest u else none

inductive Inspected (r : Objects.Value) (i : ObjectId) : Samples → World → World → Prop where
  | nil : Inspected r i [] h h
  | cons : k < Arrays.maxLength → Lookup h (Assign.indexKey k) (.primitive d) (.object i) h →
      Expected h r e d t → Inspected r i rest t u → Inspected r i ((k,e) :: rest) h u

theorem inspected (ok : inspect r i fields h = some u) : Inspected r i fields h u := by
  induction fields generalizing h with
  | nil => cases ok; exact .nil
  | cons p more ih =>
    obtain ⟨k,e⟩ := p
    obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next x t =>
      have prop := looked read
      cases stable prop
      obtain ⟨⟨d,v⟩,ev,tail⟩ := Assign.bind_some_iff.mp rest
      change (if k < Arrays.maxLength ∧ x = .primitive d then inspect r i more v else none) = some u at tail
      split at tail
      next eq =>
        obtain ⟨bound,rfl⟩ := eq
        exact .cons bound prop (expected ev) (ih tail)
      next => cases tail
    next => cases rest

end JsProof.Test262.StringSplitProbe
