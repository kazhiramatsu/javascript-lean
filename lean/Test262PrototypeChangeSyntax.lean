import Test262PrototypeChangeRun

/-! Inputs are closed literal expressions, hoisted identifiers and
intrinsic references. Property reads and one-field object literals
exclude names of omitted intrinsics. The prototype accessor has its
own grammar and is installed only in the legacy realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open DescriptorScripts.Parser (Tokens Reader)
open DescriptorScripts (localName)
open Assignments (ascii)
open Values (Datum Text)

def ordinaryName (key : Text) :=
  DescriptorScripts.functionKey key && DescriptorScripts.freshField key &&
    (Objects.Key.string key).arrayIndex.isNone

def literal : Reader Datum
  | .word "true" :: ts => some (.flag true,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .word "null" :: ts => some (.null,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | .decimal n :: ts => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),ts)
  | .bigint n :: ts => some (.big n,ts)
  | .text text :: ts => some (.text text,ts)
  | _ => none

def descriptorInput : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp ::
    .word "Object" :: .dot :: .word "prototype" :: .comma :: .text key :: .rp :: ts => do
    guard (decide (key = ascii "__proto__"))
    return ts
  | _ => none

def readAtom : Reader Atom
  | .word "Object" :: .dot :: .word "prototype" :: ts => some (.objectProto,ts)
  | .word "Array" :: .dot :: .word "prototype" :: ts => some (.arrayProto,ts)
  | .word "Object" :: .dot :: .word "create" :: .lp :: .word "null" :: .rp :: ts =>
    some (.create none,ts)
  | .word "Object" :: .dot :: .word "create" :: .lp :: .word x :: .rp :: ts => do
    guard (localName x)
    return (.create (some x),ts)
  | .lc :: .rc :: ts => some (.fresh,ts)
  | .lc :: .word k :: .colon :: .word x :: .rc :: ts => do
    guard (ordinaryName (ascii k) && localName x)
    return (.decorated (ascii k) x,ts)
  | .word "Symbol" :: .lp :: .rp :: ts
  | .word "Symbol" :: .lp :: .text _ :: .rp :: ts
  | .word "Symbol" :: .lp :: .decimal _ :: .rp :: ts => some (.symbol,ts)
  | ts => do
    if let some (.dot :: .word key :: more) := descriptorInput ts then
      guard (key == "get" || key == "set")
      return (.method (key == "set"),more)
    if let some (v,tail) := literal ts then return (.literal v,tail)
    let .word x :: rest := ts | none
    guard (localName x)
    return (.variableRef x,rest)

def args : Reader (Atom × Atom) := fun ts => do
  let (first,tail) ← readAtom ts
  match tail with
  | .rp :: rest => return ((first,.literal .undef),rest)
  | .comma :: more =>
    let (second,.rp :: rest) ← readAtom more | none
    return ((first,second),rest)
  | _ => none

def unary (op : Atom → Action) : Reader Action := fun ts => do
  let (arg,.rp :: rest) ← readAtom ts | none
  return (op arg,rest)

def operation : Reader Action
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: ts => unary .prototype ts
  | .word "Object" :: .dot :: .word "preventExtensions" :: .lp :: ts => unary .prevent ts
  | .word target :: .dot :: .word "setPrototypeOf" :: .lp :: ts => do
    guard (target == "Object" || target == "Reflect")
    let ((x,y),more) ← args ts
    return (.invoke (if target == "Object" then .object else .reflect) x y,more)
  | .word x :: .dot :: .word "call" :: .lp :: ts => do
    guard (localName x)
    let ((a,b),rest) ← args ts
    return (.legacyCall x a b,rest)
  | .word "typeof" :: .word x :: ts => do
    guard (localName x)
    return (.typeofRef x,ts)
  | ts => do
    let (first,more) ← readAtom ts
    match more with
    | .dot :: .word "__proto__" :: .gt :: value =>
      let (v,tail) ← readAtom value
      return (.assign first v,tail)
    | .dot :: .word field :: tail =>
      let .variableRef x := first | none
      guard (ordinaryName (ascii field))
      return (.member x (ascii field),tail)
    | _ => return (.read first,more)

end JsProof.Test262.PrototypeChange
