import ObjectArrayLiteralFrame
import Test262Array
import Test262LiteralLex

/-! Nested literal, elision and property-read grammar. Literal items
are primitive constants or nested literals. No expression can observe
a partially initialized array. Repeated var bindings can select a new
subarray from an earlier literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.LiteralScripts
open Objects Values

abbrev Realm := ArrayScripts.Realm
abbrev V := Objects.Value

inductive Base where
  | localRef (name : String)
  | prototype
  deriving Repr, Lean.ToExpr

inductive Expression where
  | constant (value : Datum)
  | path (base : Base) (keys : List Key)
  | typeOf (name : String)
  | instanceOf (name : String)
  | owns (name : String) (key : Key)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | prototype (key : Key) (value : Datum)
  | declare (name : String) (entries : Arrays.Contents)
  | bind (name : String) (e : Expression)
  | same (negate : Bool) (x y : Expression)
  | branch (x y : Expression) (failureArg : Option Expression)
  deriving Repr, Lean.ToExpr

namespace Parser
open Assignments.Parser

def localName (s : String) : Bool := ["a","array","arr","subarray"].contains s

private def constant (xs : Tokens) : Option (Datum × Tokens) := do
  let (num,tail) ← ArrayScripts.Parser.constant xs
  return (num.value,tail)

private def afterItem (xs : Tokens) : Option Tokens :=
  match xs with
  | .rb :: _ => some xs
  | .comma :: tail => some tail
  | _ => none

def entries : Nat → Reader Arrays.Contents
  | 0, _ => none
  | _+1, .rb :: tail => some (.empty,tail)
  | n+1, .comma :: more => do
    let (items,tail) ← entries n more
    return (.hole items,tail)
  | n+1, .lb :: xs => do
    let (nested,more) ← entries n xs
    let (items,tail) ← entries n (← afterItem more)
    return (.nested nested items,tail)
  | n+1, xs => do
    let (value,more) ← constant xs
    let (items,tail) ← entries n (← afterItem more)
    return (.item (.primitive value) items,tail)

private def keys : Reader (List Key)
  | .lb :: .decimal index :: .rb :: more => do
    guard (index < Arrays.maxLength)
    let (tail,rest) ← keys more
    return (Assign.indexKey index :: tail,rest)
  | .dot :: .word "length" :: tail => some ([Assign.lengthKey],tail)
  | .dot :: .word "toString" :: tail =>
    some ([.string (Assignments.ascii "toString")],tail)
  | xs => some ([],xs)

private def path (base : Base) (xs : Tokens) : Option (Expression × Tokens) := do
  let (ks,tail) ← keys xs
  return (.path base ks,tail)

def expression : Reader Expression
  | .word "typeof" :: .word id :: tail =>
    if localName id then some (.typeOf id,tail) else none
  | .word id :: .word "instanceof" :: .word "Array" :: tail =>
    if localName id then some (.instanceOf id,tail) else none
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: .text name :: .rp :: tail => do
    guard (localName id && (Key.string name).arrayIndex.isSome)
    return (.owns id (.string name),tail)
  | .word "Array" :: .dot :: .word "prototype" :: tail => path .prototype tail
  | xs => do
    if let .word id :: rest := xs then
      if localName id then return ← path (.localRef id) rest
    let (value,tail) ← constant xs
    return (.constant value,tail)

private def onFailure : Reader (Option Expression)
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: xs => do
    match xs with
    | .rp :: .semi :: .rc :: tail => return (none,tail)
    | .sign false :: .lp :: body =>
      let (arg,.rp :: .rp :: .semi :: .rc :: tail) ← expression body | none
      return (some arg,tail)
    | _ => none
  | _ => none

private def prototype : Reader Statement
  | .word "Array" :: .dot :: .word "prototype" :: .comma :: .text name :: .comma ::
    .lc :: .word "value" :: .colon :: xs => do
    guard (Key.string name).arrayIndex.isSome
    let (value,.comma :: .word "writable" :: .colon :: .word "false" :: .comma ::
      .word "configurable" :: .colon :: .word "true" :: .rc :: .rp :: .semi ::
      tail) ← constant xs | none
    return (.prototype (.string name) value,tail)
  | _ => none

private def assertionEnd : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: tail | .rp :: .semi :: tail => some tail
  | _ => none

private def statement : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => prototype xs
  | .word "var" :: .word id :: .gt :: .lb :: xs => do
    guard (localName id)
    let (items,.semi :: tail) ← entries xs.length xs | none
    return (.declare id items,tail)
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (e,.semi :: tail) ← expression xs | none
    return (.bind id e,tail)
  | .word "if" :: .lp :: xs => do
    let (x,.equal true true :: more) ← expression xs | none
    let (y,.rp :: .lc :: body) ← expression more | none
    let (fallback,tail) ← onFailure body
    return (.branch x y fallback,tail)
  | .word "assert" :: .dot :: .word which :: .lp :: xs => do
    guard (which = "sameValue" ∨ which = "notSameValue")
    let (x,.comma :: more) ← expression xs | none
    let (y,rest) ← expression more
    return (.same (which == "notSameValue") x y,← assertionEnd rest)
  | .word "assert" :: .lp :: xs => do
    let (.owns id k,rest) ← expression xs | none
    return (.same false (.owns id k) (.constant (.flag true)),← assertionEnd rest)
  | _ => none

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements n tail)

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) :=
  Parser.statements ts.length (ts.map Source.Token.kind)

end JsProof.Test262.LiteralScripts
