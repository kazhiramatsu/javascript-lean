import Test262DescriptorArgumentsRead

/-! Literal fields and callbacks. Parameter use and writes to a captured
Script binding have separate productions. The only wrapped primitives
admitted here have no user code during construction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

namespace Parser

def fieldKey : Reader Text
  | .word name :: xs => some (Assignments.ascii name,xs)
  | .text units :: xs => some (units,xs)
  | .decimal n :: xs => do
    guard (n ≤ 2^53)
    return ((Nat.toDigits 10 n).map Char.toNat,xs)
  | _ => none

-- A concise method, not an object literal setter. The function becomes
-- a setter only when ToPropertyDescriptor consumes the "set" field.
private def memberValue (one : Reader Expr) : Reader (Text × Expr)
  | .word "set" :: .lp :: .word param :: .rp :: .lc :: .word name ::
    .sign false :: .gt :: .decimal 1 :: .semi :: .rc :: rest => do
    guard (localName param && localName name && name != param)
    return ((Assignments.ascii "set",.closure (.increment name)),rest)
  | xs => do
    let (k,.colon :: more) ← fieldKey xs | none
    guard (ordinaryName k)
    match more with
    | .lp :: .rp :: .question :: body => do
      let (v,tail) ← SearchScripts.Parser.scalar body
      return ((k,.closure (.arrowConstant v)),tail)
    | _ => do
      let (v,tail) ← one more
      return ((k,v),tail)

private def fields (one : Reader Expr) : Nat → Expr → Reader Expr
  | _, obj, .rc :: xs => some (obj,xs)
  | fuel+1, obj, xs => do
    let ((k,v),tail) ← memberValue one xs
    let updated := Expr.field obj k v
    match tail with
    | .rc :: rest => return (updated,rest)
    | .comma :: rest => fields one fuel updated rest
    | _ => none
  | _, _, _ => none

private def endBody : Tokens → Option Tokens
  | .rc :: xs | .semi :: .rc :: xs => some xs
  | _ => none

private def getter : Reader Body
  | .word "return" :: .word "arguments" :: xs => do return (.returnsArguments,← endBody xs)
  | .rc :: xs => some (.empty,xs)
  | .word "return" :: .word x :: .dot :: .word field :: xs => do
    let key := Assignments.ascii field
    guard ((localName x || x == "this") && ordinaryName key)
    return (.observe x key,← endBody xs)
  | .word "return" :: ts => do
    if let some (v,tail) := SearchScripts.Parser.scalar ts then
      return (.constant v,← endBody tail)
    let .word x :: xs := ts | none
    guard (localName x)
    return (.read x,← endBody xs)
  | _ => none

private def setter (param : String) : Reader Body
  | .rc :: xs => some (.empty,xs)
  | .word x :: .gt :: .word rhs :: tail => do
    guard (localName x && x != param && rhs == param)
    return (.write x,← endBody tail)
  | .word x :: .dot :: .word field :: .gt :: .word rhs :: tail => do
    let key := Assignments.ascii field
    guard ((localName x || x == "this") && x != param && rhs == param && ordinaryName key)
    return (.store x key,← endBody tail)
  | _ => none

def functionBody : Reader Body
  | .lp :: .rp :: .lc :: body => getter body
  | .lp :: .word param :: .rp :: .lc :: body => do
    guard (localName param)
    if let some result := setter param body then return result
    let (action,rest) ← getter body
    match action with
    | .constant _ => return (action,rest)
    | .read name | .observe name _ => do
      guard (name != param)
      return (action,rest)
    | _ => none
  | _ => none

private def construct (ctor : String) : Reader Expr
  | .rp :: xs => do
    if localName ctor then return (.instance ctor,xs)
    if ctor = "Object" then return (.literal,xs)
    if ctor = "Array" then return (.array [],xs)
    if ctor = "String" then return (.boxed (.constant (.text [])),xs)
    if ctor = "Number" then return (.boxed (.constant (.whole false 0)),xs)
    if ctor = "Boolean" then return (.boxed (.constant (.flag false)),xs)
    if ctor = "Error" then return (.errorBox none,xs)
    guard (["Date","RegExp"].contains ctor)
    return (.opaque,xs)
  | xs => do
    let (x,.rp :: rest) ← SearchScripts.Parser.scalar xs | none
    match ctor, x with
    | "String", .constant (.text _) | "Boolean", .constant (.flag _)
    | "Number", .constant (.whole _ _) | "Number", .decimal .. => return (.boxed x,rest)
    | "Error", .constant (.text units) => return (.errorBox (some units),rest)
    | "Date", .constant (.whole _ _) => return (.opaque,rest)
    | _, _ => none

private def method (name : String) : Option Op :=
  match name with
  | "defineProperty" => some (.define false)
  | "defineProperties" => some .defineMany
  | "getOwnPropertyDescriptor" => some .descriptor
  | "getPrototypeOf" => some .prototype
  | "create" => some .create
  | "isExtensible" => some .extensible
  | "preventExtensions" => some .prevent
  | "seal" => some (.integrity (.set .sealed))
  | "freeze" => some (.integrity (.set .frozen))
  | "isSealed" => some (.integrity (.check .sealed))
  | "isFrozen" => some (.integrity (.check .frozen))
  | _ => none

private def call (one : Reader Expr) (op : Op) (xs : Tokens) : Option (Expr × Tokens) := do
  let (base,more) ← one xs
  match op,more with
  | .prevent, .rp :: rest | .extensible, .rp :: rest | .create, .rp :: rest
  | .integrity _, .rp :: rest | .prototype, .rp :: rest =>
    return (.apply op base undef undef,rest)
  | .define _, .comma :: next => do
    let (key,.comma :: tail) ← one next | none
    let (attrs,.rp :: rest) ← one tail | none
    return (.apply op base key attrs,rest)
  | .create, .comma :: next | .defineMany, .comma :: next | .descriptor, .comma :: next => do
    let (arg,.rp :: rest) ← one next | none
    return (.apply op base arg undef,rest)
  | _,_ => none

private def slots : Nat → Reader (List (Option Scalar))
  | _, .rb :: xs => some ([],xs)
  | n+1, .comma :: xs => do
    let (items,rest) ← slots n xs
    return (none :: items,rest)
  | n+1, xs => do
    let (v,tail) ← SearchScripts.Parser.scalar xs
    match tail with
    | .rb :: rest => return ([some v],rest)
    | .comma :: more => do
      let (items,rest) ← slots n more
      return (some v :: items,rest)
    | _ => none
  | 0, _ => none

def primary (one : Reader Expr) : Reader Expr
  | .lp :: .word "function" :: xs => returnedArguments xs
  | .lp :: xs => do
    let (term,.rp :: rest) ← one xs | none
    return (term,rest)
  | .lc :: xs => fields one xs.length .literal xs
  | .lb :: .rb :: .lb :: .word "Symbol" :: .dot :: .word "iterator" :: .rb :: rest =>
    some (.arrayValues,rest)
  | .word "Symbol" :: .dot :: .word "iterator" :: xs => some (.iteratorSymbol,xs)
  | .lb :: xs => do
    let (items,rest) ← slots xs.length xs
    return (.array items,rest)
  | .word "arguments" :: xs => some (.name "arguments",xs)
  | .word "new" :: .word ctor :: .lp :: xs => construct ctor xs
  | .word "function" :: xs => do
    let (body,rest) ← functionBody xs
    return (.closure body,rest)
  | .word "Symbol" :: .lp :: .rp :: xs
  | .word "Symbol" :: .lp :: .text _ :: .rp :: xs => some (.symbol,xs)
  | .word "Object" :: .dot :: .word name :: .lp :: xs => do
    call one (← method name) xs
  | .word "Reflect" :: .dot :: .word "defineProperty" :: .lp :: xs =>
    call one (.define true) xs
  | ts => do
    if let some (p,rest) := SearchScripts.Parser.scalar ts then return (.scalar p,rest)
    let .word id :: xs := ts | none
    guard (localName id)
    if let .lp :: .rp :: rest := xs then return (.call id,rest)
    return (.name id,xs)

end Parser

end JsProof.Test262.DescriptorScripts
