import Test262AssignInputs

/-! Closed sequences of declarations, integrity operations, Object.assign
and assertion calls. The two supported forms of assert.throws callback
contain exactly one assignment call. Every statement consumes its full
terminating punctuation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.Assignments
open Values
namespace Parser

private def observe : Reader Observation
  | .word "typeof" :: .word id :: xs =>
    if localName id then some (.typeOf id,xs) else none
  | .word "Object" :: .dot :: .word "getOwnPropertyNames" :: .lp :: .word id :: .rp ::
      .dot :: .word "length" :: xs => if localName id then some (.ownNamesLength id,xs) else none
  | .word id :: rest => do
    guard (localName id)
    match rest with
    | .dot :: .word "valueOf" :: .lp :: .rp :: xs => return (.valueOf id,xs)
    | .dot :: .word "toString" :: .lp :: .rp :: xs => return (.toString id,xs)
    | .dot :: .word key :: xs => return (.access id (.string (ascii key)),xs)
    | .lb :: .decimal n :: .rb :: xs =>
      guard (n < 4294967295)
      return (.access id (.string ((Nat.toDigits 10 n).map Char.toNat)),xs)
    | .lb :: .word sym :: .rb :: xs => do
      guard (localName sym)
      return (.access id (.symbol sym),xs)
    | _ => return (.variableRef id,rest)
  | _ => none

private def texts : Tokens → Option (List Text × Tokens)
  | .text s :: .rb :: xs => some ([s],xs)
  | .text s :: .comma :: xs => do
    let (ss,rest) ← texts xs
    return (s :: ss,rest)
  | _ => none

private def sameValue (xs : Tokens) : Option (Statement × Tokens) := do
  let (obs,.comma :: more) ← observe xs | none
  let (value,tail) ← atom more
  match tail with
  | .rp :: .semi :: rest | .comma :: .text _ :: .rp :: .semi :: rest =>
    return (.same obs value,rest)
  | _ => none

private def throws (error : String) (body : Tokens) : Option (Statement × Tokens) := do
  guard (error = "TypeError" ∨ error = "Test262Error")
  let (action,.semi :: .rc :: .rp :: .semi :: rest) ← assignment body | none
  return (.invoke action (.throws (error == "TypeError")),rest)

private def assertion : Reader Statement
  | .dot :: .word "sameValue" :: .lp :: xs => sameValue xs
  | .dot :: .word "throws" :: .lp :: .word error :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: body => throws error body
  | .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .lp :: .rp :: .question :: .lc :: body => throws error body
  | .lp :: .bang :: .word "Object" :: .dot :: .word "prototype" :: .dot ::
      .word "hasOwnProperty" :: .dot :: .word "call" :: .lp :: .word id :: .comma ::
      .text key :: .rp :: .comma :: .text _ :: .rp :: .semi :: rest => do
    guard (localName id)
    return (.absent id key,rest)
  | .dot :: .word "compareArray" :: .lp :: .word "log" :: .comma :: .lb :: list => do
    let (expected,.rp :: .semi :: rest) ← texts list | none
    return (.compare expected,rest)
  | _ => none

private def invoke (usage : Use) (xs : Tokens) : Option (Statement × Tokens) := do
  let (action,.semi :: rest) ← assignment xs | none
  return (.invoke action usage,rest)

private def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "var" :: .word "log" :: .gt :: .lb :: .rb :: .semi :: rest => some (.startLog,rest)
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    if let some assignment := invoke (.declare id) xs then return assignment
    let (initial,.semi :: rest) ← input xs | none
    return (.declare id initial,rest)
  | .word "var" :: .word id :: .semi :: rest => do
    guard (localName id)
    return (.declare id (.base (.atom (.constant .undef))),rest)
  | .word id :: .gt :: xs => do
    guard (localName id)
    invoke (.store id) xs
  | .word "Object" :: .dot :: xs => do
    let all := Source.Kind.word "Object" :: .dot :: xs
    if let some assignment := invoke .ignore all then return assignment
    let (op,.semi :: rest) ← input all | none
    return (.effect op,rest)
  | _ => none

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (s,rest) ← statement ts
    return s :: (← statements n rest)

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) :=
  Parser.statements ts.length (ts.map Source.Token.kind)

end JsProof.Test262.Assignments
