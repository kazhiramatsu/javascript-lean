import Test262NumberSurfaceRun

/-! The constructor and the name used in each observation determine
the binding. All property reads have to agree with that binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.NumberSurface
open BoundInvocation (Reader Input)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open Assignments (ascii)

abbrev lexAll := BoundInvocation.lexAll

def Constant.owner : Constant → String
  | .sqrtHalf => "Math"
  | _ => "Number"

def constant (owner : String) (name : Values.Text) : Option Constant :=
  (numberConstants ++ [Constant.sqrtHalf]).find? fun k => decide (owner = k.owner ∧ name = ascii k.name)

theorem resolved {owner : String} {name : Values.Text} {k : Constant}
    (eq : constant owner name = some k) : owner = k.owner ∧ name = ascii k.name := by
  unfold constant at eq
  have test := List.find?_some eq
  exact of_decide_eq_true test

def localName (s : String) : Bool :=
  BoundInvocation.identifier s && !["assert","verifyNotWritable","verifyNotEnumerable",
    "verifyNotConfigurable","TypeError","Test262Error","Object","Number","Math","isFinite"].contains s

def ownScript (name : Values.Text) (ts : Input) : Option Program := do
  match ← finish ts with
  | [] => return .own name none
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Number" :: .dot ::
    .word "length" :: .comma :: .number n :: more => do
    guard (name == ascii "length")
    let [] ← finish more | none
    return .own name (some n)
  | _ => none

def inherited (ts : Input) : Option Program := do
  let tail ← consume [.dot,.word "isPrototypeOf",.lp,.word "Number",.rp] ts
  match tail with
  | .comma :: .word yes :: rest => do
    let [] ← finish rest | none
    return .parent (← bool yes)
  | _ => none

def enumerate (id : String) (ts : Input) : Option Program := do
  guard (localName id)
  let .str k :: tail ← consume [.word "in",.word "Number",.rp,.lc,.word "assert",
    .dot,.word "notSameValue",.lp,.word id,.comma] ts | none
  let body ← consume [.rc,.word "assert",.lp] (← finish tail)
  let (hidden,rest) := match body with
    | .bang :: rest => (true,rest)
    | _ => (false,body)
  let [] ← finish (← consume [.word "Number",.dot,.word "propertyIsEnumerable",.lp,
    .str k,.rp] rest) | none
  return .visible (← constant "Number" k) hidden

def numeric : Reader Values.Datum
  | .minus :: .number n :: rest => some (.number (Values.Number.ofNat n).negate,rest)
  | ts => BoundInvocation.scalar ts

def attributeValue (id name : String) : Reader Values.Datum := fun ts => do
  let (d,tail) ← numeric (← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word id,.dot,.word name,.comma] ts)
  return (d,← finish tail)

end JsProof.Test262.NumberSurface
