import Test262RegExpLockedModel

/-! Read the complete helper calls, saved references and strict-mode
exception handler. A trial function body has no free references and
is never called during the write probe. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpLocked
open Objects
open StringScripts (World State)
open PrimitiveHome (key)
open StringMatchIterator (ctor)
open StringFlags (prototype)
open RegExpIterator (globalId initial)

abbrev lexAll := DataViewNumericScan.lexAll
abbrev Tokens := List Lex.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
open MethodFacts.Parser (close)

def fresh (x : String) :=
  Realm.scriptIdentifier x && !["RegExp","verifyProperty","verifyNotWritable",
    "verifyNotConfigurable","Test262Error","TypeError","assert"].contains x

def restricted : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => restricted ts

def flag : Reader Bool
  | .word "true" :: t => some (true,t)
  | .word "false" :: t => some (false,t)
  | _ => none

def descriptor : Tokens → Option (Bool × Bool × Bool)
  | .word "writable" :: .colon :: t => do
    let (w,.comma :: .word "enumerable" :: .colon :: t) ← flag t | none
    let (e,.comma :: .word "configurable" :: .colon :: t) ← flag t | none
    let (c,t) ← flag t
    match t with
    | [.rc,.rp,.semi] | [.comma,.rc,.rp,.semi] => return (w,e,c)
    | _ => none
  | _ => none

def create : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
    .text [] :: .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word readName :: .dot :: .word "lastIndex" :: .comma :: .decimal n :: t => do
    guard (fresh name && readName == name)
    let .word "verifyProperty" :: .lp :: .word checked :: .comma :: .text k :: .comma ::
      .lc :: t ← close t | none
    guard (checked == name && decide (Key.string k = indexKey))
    let (w,e,c) ← descriptor t
    return .index n w e c
  | _ => none

def own : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "RegExp" :: .dot ::
      .word "hasOwnProperty" :: .lp :: .text k :: .rp :: .comma :: t => do
    guard (decide (Key.string k = protoKey))
    let (b,t) ← flag t
    return (b,← close t)
  | _ => none

def compare (expected : String) : Tokens → Option Bool
  | .word "assert" :: .dot :: .word method :: .lp :: .word "RegExp" :: .dot ::
      .word "prototype" :: .comma :: .word saved :: t => do
    guard (saved == expected)
    let [] ← close t | none
    match method with
    | "sameValue" => some true
    | "notSameValue" => some false
    | _ => none
  | _ => none

def trialBody : Tokens → Option Tokens
  | .text _ :: .semi :: .rc :: .rp :: .semi :: t => some t
  | _ => none

def write : Tokens → Option Bool
  | .word "var" :: .word x :: .gt :: .word "RegExp" :: .dot :: .word "prototype" :: .semi ::
    .word "verifyNotWritable" :: .lp :: .word "RegExp" :: .comma :: .text k :: .comma ::
    .word "null" :: .comma :: .word "function" :: .lp :: .rp :: .lc :: .word "return" :: t => do
    guard (fresh x && decide (Key.string k = protoKey))
    compare x (← trialBody t)
  | _ => none

def remains : Tokens → Option Unit
  | [.word "if",.lp,.word "RegExp",.dot,.word "hasOwnProperty",.lp,.text k,.rp,
    .equal true true,.word "true",.rp,.lc,.word "throw",.word "new",.word "Test262Error",
    .lp,.text _,.rp,.semi,.rc] => guard (decide (Key.string k = protoKey))
  | _ => none

def handler : Tokens → Option Unit
  | .word "catch" :: .lp :: .word caught :: .rp :: .lc :: .word "if" :: .lp ::
      .word tested :: .word "instanceof" :: .word "Test262Error" :: .rp :: .lc ::
      .word "throw" :: .word thrown :: .semi :: .rc :: .word "assert" :: .lp ::
      .word finalTest :: .word "instanceof" :: .word "TypeError" :: .rp :: .semi ::
      .rc :: t => do
    guard (fresh caught && tested == caught && thrown == caught && finalTest == caught)
    remains t
  | _ => none

def erase : Tokens → Option Bool
  | .word "verifyNotConfigurable" :: .lp :: .word "RegExp" :: .comma :: .text k :: .rp ::
      .semi :: .word "try" :: .lc :: .word "assert" :: .dot :: .word "sameValue" ::
      .lp :: .word "delete" :: .word "RegExp" :: .dot :: .word "prototype" :: .comma :: t => do
    guard (decide (Key.string k = protoKey))
    let (answer,.rp :: .semi :: .rc :: rest) ← flag t | none
    handler rest
    return answer
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let xs : Tokens := ts.map (·.kind)
  match xs with
  | .word "var" :: _ => create xs
  | _ =>
    let (before,t) ← own xs
    match t with
    | .word "var" :: _ => return .write before (← write t)
    | _ => return .erase before (← erase t)

end JsProof.Test262.RegExpLocked
