import Test262Source

/-! Closed, three-argument verifyProperty calls on built-in names.
The descriptor literal is entirely data with explicit boolean attributes.
One complete statement is admitted, since the default helper can delete
the tested property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Properties
open Values

structure Method where
  owner : List String
  key : String
  name : String
  length : Nat
  deriving Repr, Lean.ToExpr

abbrev Table := List Method

inductive Expected where
  | text (units : Text)
  | number (magnitude : Nat)
  deriving Repr, Lean.ToExpr

structure Statement where
  target : List String
  property : String
  value : Option Expected
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

private abbrev Input := List Source.Kind

private def ascii (units : Text) : Option String :=
  if units.all (fun u => u < 128) then some (String.ofList (units.map Char.ofNat)) else none

-- These roots are ordinary global names of the standard library. Other
-- paths are resolved only when they match a row in the supplied table.
private def root (s : String) : Bool :=
  match bytes s with
  | [] => false
  | c :: _ => ('A' ≤ c && c ≤ 'Z') ||
    ["this","eval","decodeURI","decodeURIComponent","encodeURI","encodeURIComponent","escape",
     "globalThis","isFinite","isNaN","parseFloat","parseInt","unescape"].contains s

private def path (rev : List String) : Input → Option (List String × String × Input)
  | .dot :: .word name :: rest => path (name :: rev) rest
  | .lb :: .text units :: .rb :: rest => do
    let name ← ascii units
    path (name :: rev) rest
  | .comma :: .text units :: .comma :: .lc :: rest => do
    let prop ← ascii units
    return (rev.reverse,prop,rest)
  | _ => none

-- Literal fields carry no side effects. Recognize permutations while
-- rejecting repeated names after decoding quoted keys.
private structure Fields where
  value : Option Expected := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

private def fieldKey : Source.Kind → Option String
  | .word name => some name
  | .text units => ascii units
  | _ => none

private def boolean : Source.Kind → Option Bool
  | .word "true" => some true
  | .word "false" => some false
  | _ => none

private def literal : Source.Kind → Option Expected
  | .text units => some (.text units)
  | .decimal n => if n ≤ 2^53 then some (.number n) else none
  | _ => none

private def insert (fields : Fields) (key value : Source.Kind) : Option Fields := do
  match ← fieldKey key with
  | "value" =>
    guard fields.value.isNone
    return { fields with value := some (← literal value) }
  | "writable" =>
    guard fields.writable.isNone
    return { fields with writable := some (← boolean value) }
  | "enumerable" =>
    guard fields.enumerable.isNone
    return { fields with enumerable := some (← boolean value) }
  | "configurable" =>
    guard fields.configurable.isNone
    return { fields with configurable := some (← boolean value) }
  | _ => none

private def fields (acc : Fields) : Input → Option Fields
  | [.rc,.rp,.semi] => some acc
  | [key,.colon,value,.rc,.rp,.semi] => insert acc key value
  | key :: .colon :: value :: .comma :: more => do
    fields (← insert acc key value) more
  | _ => none

def parse (ts : Source.Tokens) : Option (List Statement) := do
  let .word "verifyProperty" :: .lp :: .word first :: rest := ts.map Source.Token.kind | none
  guard (root first)
  let (target,property,attrs) ← path [first] rest
  let desc ← fields {} attrs
  return [⟨target,property,desc.value,← desc.writable,← desc.enumerable,← desc.configurable⟩]

end JsProof.Test262.Properties
