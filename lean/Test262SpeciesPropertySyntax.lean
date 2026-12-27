import Test262Species
import Test262DescriptorSteps

/-! A constructor may install a data descriptor on its new receiver,
or on an explicitly returned fresh Array. Its attributes and the later
verifyProperty expectation are independent source expressions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProperties
open Objects

abbrev V := Objects.Value
abbrev Realm := SpeciesScripts.Realm
abbrev State := SpeciesScripts.State
abbrev Store := DescriptorScripts.Store
abbrev Expr := DescriptorScripts.Expr
abbrev Scalar := SearchScripts.Scalar
abbrev Tokens := SpeciesScripts.Tokens
abbrev Reader := SpeciesScripts.Reader
abbrev lexAll := AccessorScan.lexAll

structure Property where
  key : Expr
  attrs : Expr
  deriving Repr, Lean.ToExpr

structure Constructor where
  argument : String
  returnedArray : Option String
  definition : Property
  deriving Repr, Lean.ToExpr

inductive Operation where
  | map (value : Nat)
  | filter
  | flat
  | flatMap
  deriving Repr, Lean.ToExpr

def Operation.method : Operation → SpeciesScripts.Method
  | .map _ => .map
  | .filter => .filter
  | .flat => .flat
  | .flatMap => .flatMap

structure Program where
  global : Option String
  ctor : Constructor
  source : String
  items : List Scalar
  nested : Bool
  op : Operation
  result : String
  expected : Property
  deriving Repr, Lean.ToExpr

def zeroKey : Expr → Bool
  | .scalar (.constant (.whole false 0)) => true
  | .scalar (.constant (.text [48])) => true
  | _ => false

def field (key : Values.Text) (value : Expr) : Bool :=
  match value with
  | .scalar (.constant (.whole false n)) =>
    key == Assignments.ascii "value" && n ≤ ArraySearch.limit
  | .scalar (.constant (.flag _)) =>
    key == Assignments.ascii "writable" || key == Assignments.ascii "enumerable" ||
      key == Assignments.ascii "configurable"
  | _ => false

def keys : Expr → Option (List Values.Text)
  | .literal => some []
  | .field previous key value => do
    guard (field key value)
    let names ← keys previous
    guard (!names.contains key)
    return key :: names
  | _ => none

def data (p : Property) : Bool :=
  zeroKey p.key && (keys p.attrs).any (fun seen => seen.length == 4)

def valid (p : Program) : Bool :=
  let id := JsProof.Test262.Realm.scriptIdentifier
  id p.source && id p.result && p.source != p.result &&
  id p.ctor.argument && !p.ctor.returnedArray.any (fun x => !id x || x == p.ctor.argument) &&
  !p.global.any (fun x => !id x || x == p.source || x == p.result) &&
  !p.items.isEmpty && p.items.all (fun s => match s with
    | .constant (.whole false n) => decide (n ≤ ArraySearch.limit)
    | _ => false) &&
  data p.ctor.definition && data p.expected

theorem zero_key {e : Expr} (ok : zeroKey e = true) :
    e = .scalar (.constant (.whole false 0)) ∨ e = .scalar (.constant (.text (Assignments.ascii "0"))) := by
  unfold zeroKey at ok
  split at ok
  · exact .inl rfl
  · exact .inr rfl
  · cases ok

theorem expected_values {p : Program} (ok : valid p = true) :
    data p.ctor.definition = true ∧ data p.expected = true := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.2,ok.2⟩

end JsProof.Test262.SpeciesProperties
