import Test262AggregateFieldsPrototype
import Test262GlobalPrimitiveRead

/-!
Parse the actual literals, expected strings and flags independently. Variable names are fixed and distinct. A line terminator after return would enable ASI and must not be accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateFields
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open Objects.Conversion (toStringKey)
open Objects.ErrorText (messageKey nameKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension Changed)
open ErrorIdentity (Target place seed Ready)

open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean)

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match Runtime.Lex.scan false (input.length+1) false input with
  | none => reject "aggregate-fields" "unsupported token"
  | some ts => .ok ts

def flag (s : String) (ts : Tokens) : Option (Bool × Tokens) := do
  boolean (← take [.comma,.word s,.colon] ts)

def expectation (onInstance : Bool) (ts : Tokens) : Option (Expected × Tokens) := do
  let (v,a) ← string (← take [.comma,.lc,.word "value",.colon] ts)
  let (x,b) ← flag (if onInstance then "writable" else "enumerable") a
  let (y,c) ← flag (if onInstance then "enumerable" else "writable") b
  let (z,d) ← flag "configurable" c
  let tail ← take ((if onInstance then [.comma] else []) ++ [.rc,.rp,.semi]) d
  let attrs := if onInstance then ErrorCause.Attributes.mk x y z else ⟨y,x,z⟩
  return (⟨v,attrs⟩,tail)

def prototype := [Lexeme.word "AggregateError",.dot,.word "prototype"]

def field (ts : Tokens) : Option Program := do
  let (key,t) ← string (← take ([.word "verifyProperty",.lp] ++ prototype ++ [.comma]) ts)
  let k ← if key = ascii "name" then some Field.name else
    if key = ascii "message" then some Field.message else none
  let (value,[]) ← expectation false t | none
  return .builtin k value

def beginCase (name : String) : List Lexeme :=
  [.word "var",.word name,.eq,.word "new",.word "AggregateError",.lp,.lb,.rb]

def argument (ts : Tokens) : Option (Message × Tokens) := do
  match ts with
  | ⟨.str s,_⟩::more => return (.text s,more)
  | ⟨.word "false",_⟩::more => return (.flag false,more)
  | ⟨.word "true",_⟩::more => return (.flag true,more)
  | ⟨.word "null",_⟩::more => return (.null,more)
  | ⟨.number 42,_⟩::more => return (.number,more)
  | _ =>
    let ⟨.str s,false⟩::more ← take [.lc,.word "toString",.lp,.rp,.lc,.word "return"] ts | none
    return (.custom s,← take [.semi,.rc,.rc] more)

def checks : List String → Tokens → Option (List Test)
  | [],[] => some []
  | name::names,ts => do
    let (m,t) ← argument (← take (beginCase name ++ [.comma]) ts)
    let (e,u) ← expectation true (← take [.rp,.semi,.word "verifyProperty",.lp,
      .word name,.comma,.str (ascii "message")] t)
    return ⟨m,some e⟩ :: (← checks names u)
  | _,_ => none

def same := [Lexeme.word "assert",.dot,.word "sameValue",.lp]

def absent (name : String) (supplied : Bool) (ts : Tokens) : Option Tokens := do
  let (_,tail) ← string (← take (beginCase name ++ (if supplied then [.comma,.word "undefined"] else []) ++
    [.rp,.semi] ++ same ++ [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
      .dot,.word "call",.lp,.word name,.comma,.str (ascii "message"),.rp,.comma,.word "false",.comma]) ts)
  take [.rp,.semi] tail

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "assert",_⟩::_ =>
    let [] ← take (same ++ prototype ++ [.dot,.word "hasOwnProperty",.lp,.str (ascii "errors"),
      .rp,.comma,.word "false",.rp,.semi]) ts | none
    return .absentErrors
  | ⟨.word "verifyProperty",_⟩::_ => field ts
  | ⟨.word "var",_⟩::⟨.word "obj",_⟩::_ => return .cases true (← checks ["obj"] ts)
  | _ =>
    match absent "case1" true ts with
    | some u =>
      let [] ← absent "case2" false u | none
      return .cases false [⟨.undef,none⟩,⟨.absent,none⟩]
    | none => return .cases true (← checks ["case1","case2","case3","case4","case5"] ts)

end JsProof.Test262.AggregateFields
