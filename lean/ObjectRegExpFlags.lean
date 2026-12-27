import ObjectToDescriptor

/-! ECMA-262 (2025) §§22.2.6.4 and 22.2.6.4.1. The flags accessor
is generic on ordinary objects. Only the eight individual built-in
accessors inspect the RegExp internal slot. User getters can change
the heap, throw or supply any truthy or falsy value at each step. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.RegExpFlags
open Values (Text)

inductive Flag where
  | indices | global | ignoreCase | multiline | dotAll | unicode | sets | sticky
  deriving Repr, Lean.ToExpr, DecidableEq

def order : List Flag :=
  [.indices,.global,.ignoreCase,.multiline,.dotAll,.unicode,.sets,.sticky]

def Flag.spelling : Flag → String
  | .indices => "hasIndices"
  | .global => "global"
  | .ignoreCase => "ignoreCase"
  | .multiline => "multiline"
  | .dotAll => "dotAll"
  | .unicode => "unicode"
  | .sets => "unicodeSets"
  | .sticky => "sticky"

def Flag.key (f : Flag) : Key := .string ((bytes f.spelling).map Char.toNat)

def Flag.unit : Flag → Nat
  | .indices => 100
  | .global => 103
  | .ignoreCase => 105
  | .multiline => 109
  | .dotAll => 115
  | .unicode => 117
  | .sets => 118
  | .sticky => 121

abbrev Slots := ObjectId → Option Text

def has (prototype : ObjectId) (slot : Slots) (f : Flag) : Value → Completion Value
  | .object i => match slot i with
    | some fs => .normal (.primitive (.flag (fs.contains f.unit)))
    | none => if i = prototype then .normal .undef else .typeError
  | _ => .typeError

theorem has_slot (ok : slot i = some fs) :
    has prototype slot f (.object i) = .normal (.primitive (.flag (fs.contains f.unit))) := by
  rw [has,ok]

theorem has_prototype (absent : slot prototype = none) :
    has prototype slot f (.object prototype) = .normal .undef := by
  rw [has,absent,ite_eq_left rfl]

theorem has_other (absent : slot i = none) (other : i ≠ prototype) :
    has prototype slot f (.object i) = .typeError := by
  rw [has,absent,ite_eq_right other]

def prepend (f : Flag) (yes : Bool) (s : Text) := if yes then f.unit :: s else s

variable {S : Type}

def collect (call : Calls S) (i : ObjectId) (fuel : Nat) :
    List Flag → Heap S → Option (Outcome S Text)
  | [],h => some (.normal [],h)
  | f :: fs,h => do
    let first ← get call h i f.key (.object i) fuel
    first.bind fun v t =>
      (collect call i fuel fs t).map (Outcome.map (prepend f (Properties.truthy v)))

inductive Steps (call : Calls S) (i : ObjectId) (fuel : Nat) :
    List Flag → Heap S → Outcome S Text → Prop where
  | done : Steps call i fuel [] h (.normal [],h)
  | error : Get call h i f.key (.object i) fuel (.typeError,t) →
      Steps call i fuel (f :: fs) h (.typeError,t)
  | raised : Get call h i f.key (.object i) fuel (.throwValue e,t) →
      Steps call i fuel (f :: fs) h (.throwValue e,t)
  | next : Get call h i f.key (.object i) fuel (.normal v,t) →
      Steps call i fuel fs t out →
      Steps call i fuel (f :: fs) h (out.map (prepend f (Properties.truthy v)))

def run (call : Calls S) (fuel : Nat) (h : Heap S) : Value → Option (Outcome S Value)
  | .object i => (collect call i fuel order h).map
      (Outcome.map (fun s => Value.primitive (.text s)))
  | _ => some (.typeError,h)

inductive Executed (call : Calls S) (fuel : Nat) (h : Heap S) :
    Value → Outcome S Value → Prop where
  | primitive : Executed call fuel h (.primitive d) (.typeError,h)
  | symbol : Executed call fuel h (.symbol n) (.typeError,h)
  | object : Steps call i fuel order h out →
      Executed call fuel h (.object i) (out.map fun s => Value.primitive (.text s))

end JsProof.Objects.RegExpFlags
