import Test262ArraySyntax

/-! Array and scalar expressions admitted by the Array script profile.
An elision advances the index without creating an own property. A trailing
comma after an explicit item does not introduce an additional hole. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.ArrayScripts.Parser
open Assignments.Parser Values

private def magnitude (neg : Bool) : Reader Constant
  | .decimal a :: .dot :: .decimal b :: xs =>
    if a < 10 ∧ b < 10 then some (.tenth neg a b,xs) else none
  | .decimal a :: xs =>
    if a ≤ 2^53 then some (.whole neg a,xs) else none
  | _ => none

def constant : Reader Constant
  | .word "NaN" :: xs => some (.nan,xs)
  | .word "Infinity" :: xs => some (.infinity false,xs)
  | .word "Number" :: .dot :: .word "POSITIVE_INFINITY" :: xs => some (.infinity false,xs)
  | .word "Number" :: .dot :: .word "NEGATIVE_INFINITY" :: xs => some (.infinity true,xs)
  | .word "Number" :: .dot :: .word "MAX_VALUE" :: xs => some (.greatest,xs)
  | .word "Number" :: .dot :: .word "MIN_VALUE" :: xs => some (.least,xs)
  | .word "true" :: xs => some (.flag true,xs)
  | .word "false" :: xs => some (.flag false,xs)
  | .word "null" :: xs => some (.null,xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | .text s :: xs => some (.text s,xs)
  | .sign neg :: xs => magnitude neg xs
  | xs => magnitude false xs

private def wraps (ctor : String) : Constant → Bool
  | .flag _ => ctor == "Boolean"
  | .text _ => ctor == "String"
  | .null | .undef => false
  | _ => ctor == "Number"

def atom : Reader Atom
  | .word "new" :: .word ctor :: .lp :: xs => do
    let (v,.rp :: rest) ← constant xs | none
    guard (wraps ctor v)
    return (.box v,rest)
  | .word id :: xs =>
    if localName id then some (.localRef id,xs)
    else (constant (.word id :: xs)).map (fun r => (.literal r.1,r.2))
  | xs => (constant xs).map (fun r => (.literal r.1,r.2))

private def items : Nat → Reader (List (Option Atom))
  | _, .rb :: rest => some ([],rest)
  | n+1, .comma :: xs => do
    let (vs,tail) ← items n xs
    return (none :: vs,tail)
  | n+1, xs => do
    let (v,more) ← atom xs
    match more with
    | .rb :: rest => return ([some v],rest)
    | .comma :: rest => do
      let (vs,tail) ← items n rest
      return (some v :: vs,tail)
    | _ => none
  | _, _ => none

private def args : Nat → Reader (List Atom)
  | _, .rp :: rest => some ([],rest)
  | n+1, xs => do
    let (a,more) ← atom xs
    match more with
    | .rp :: rest => return ([a],rest)
    | .comma :: rest => do
      let (vs,tail) ← args n rest
      return (a :: vs,tail)
    | _ => none
  | _, _ => none

def base : Reader Base
  | .word "Array" :: .dot :: .word "prototype" :: xs => some (.builtin .arrayProto,xs)
  | .word "Function" :: .dot :: .word "prototype" :: xs => some (.builtin .functionProto,xs)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" :: xs =>
    some (.builtin .objectString,xs)
  | .word "new" :: .word "Array" :: .lp :: xs => do
    let (vs,tail) ← args xs.length xs
    return (.invoke true vs,tail)
  | .word "Array" :: .lp :: xs => do
    let (vs,tail) ← args xs.length xs
    return (.invoke false vs,tail)
  | .word "Array" :: xs => some (.builtin .array,xs)
  | .lb :: xs => do
    let (vs,tail) ← items xs.length xs
    guard (vs.length ≤ Objects.Arrays.maxLength)
    return (.literal vs,tail)
  | xs => do
    let (a,rest) ← atom xs
    return (.atom a,rest)

private def computed : Reader Name
  | ts => do
    let (a,tail) ← atom ts
    match a with
    | .localRef _ => none
    | .box v => return (.computed true v,tail)
    | .literal v => return (.computed false v,tail)

def property : Reader Name
  | .dot :: .word name :: rest =>
    let s := Assignments.ascii name
    if safe s then some (.direct s,rest) else none
  | .lb :: xs => do
    let (k,.rb :: tail) ← computed xs | none
    return (k,tail)
  | _ => none

private def suffixExpr (b : Base) : Reader Expr
  | .dot :: .word "hasOwnProperty" :: .lp :: xs => do
    let (k,.rp :: tail) ← computed xs | none
    return (.owns b k,tail)
  | .dot :: .word "isPrototypeOf" :: .lp :: xs => do
    let .builtin proto := b | none
    let (v,.rp :: rest) ← base xs | none
    return (.inherits proto v,rest)
  | .dot :: .word m :: .lp :: .rp :: xs => do
    guard (m = "toString" ∨ m = "getClass")
    return (.callTag b (.direct (Assignments.ascii m)),xs)
  | .word "instanceof" :: .word "Array" :: xs => some (.instance b,xs)
  | ts =>
    match property ts with
    | some (k,rest) => some (.read b k,rest)
    | none => some (.base b,ts)

def expr : Reader Expr
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" ::
      .dot :: .word "call" :: .lp :: xs => do
    let (b,.rp :: rest) ← base xs | none
    return (.tag b,rest)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "hasOwnProperty" ::
      .dot :: .word "call" :: .lp :: xs => do
    let (b,.comma :: tail) ← base xs | none
    let (k,.rp :: rest) ← computed tail | none
    return (.owns b k,rest)
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: xs => do
    let (b,.rp :: rest) ← base xs | none
    return (.proto b,rest)
  | .word "typeof" :: xs => do
    let (b,rest) ← base xs
    return (.typeof b,rest)
  | xs => do
    let (b,rest) ← base xs
    suffixExpr b rest

end JsProof.Test262.ArrayScripts.Parser
