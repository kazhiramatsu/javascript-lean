import Test262RegExpInstanceStorageStep

/-! Closed helper grammar. Property names are decoded and retained
until assembly checks all four fields before and after redefinition.
Diagnostic concatenation has only bounded primitive text operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)
open TypedArrayBrands (Tokens)
open IntrinsicOwn (Part)

inductive Item where
  | trivia
  | beginData
  | opening
  | closing
  | snapshot (second : Bool)
  | same (second : Bool) (name : Part)
  | reapply (name : Part)
  | startChoices (firstMessage : Text)
  | ordinary
  | secondChoice (secondMessage : Text)
  | factory (code : Text)
  | beginProbe
  | variable
  | expected
  | helper
  | firstCall (expected : Nat)
  | literalCall (spelling : String) (expected : Nat)
  | dynamicCall (code : Text) (expected : Nat)
  | loop
  | selectChoice
  | message
  | selectReceiver
  | inspectChoice (expected : Nat)
  | declare
  | repeatOnce
  | endLoop (threshold : Nat)
  | command (c : Command)
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

def column : String → Option Part
  | "value" => some .value
  | "writable" => some .writable
  | "enumerable" => some .enumerable
  | "configurable" => some .configurable
  | _ => none

abbrev label (s : Text) := s.length ≤ 256
abbrev slot (s : Text) := s = Assignments.ascii "lastIndex"

def same : Tokens → Option Item
  | [.word "d",.dot,.word lhs,.comma,.word "expect",.dot,.word rhs,.comma,
    .word "msg",.sign false,.text diag,.sign false,.word "p",.rp,.semi] => do
    guard (lhs = rhs ∧ label diag)
    return .same false (← column lhs)
  | [.word "d",.dot,.word lhs,.comma,.word "d2",.dot,.word rhs,.comma,
    .word "msg",.sign false,.text diag,.sign false,.word "p",.sign false,
    .text suffix,.rp,.semi] => do
    guard (lhs = rhs ∧ label diag ∧ label suffix)
    return .same true (← column lhs)
  | [.word "r",.dot,.word "lastIndex",.comma,.decimal n,.rp,.semi] => do
    guard (n ≤ 9007199254740991)
    return .command (.read n)
  | [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "r",.comma,
     .text field,.rp,.dot,.word "writable",.comma,.word b,.rp,.semi] => do
    guard (slot field ∧ (b = "true" ∨ b = "false"))
    return .command (.writable (b == "true"))
  | _ => none

def argument : Lex.Kind → Option Operand
  | .decimal n => do guard (n ≤ 9007199254740991); return .number n
  | .word "obj" => some .object
  | _ => none

def defineCall : Tokens → Option Item
  | [.word "obj",.comma,.word "p",.comma,.lc,.word field,.colon,
      .word "expect",.dot,.word other,.rc,.rp,.semi] => do
    guard (field = other)
    return .reapply (← column field)
  | [.word "r",.comma,.text field,.comma,.lc,.word "value",.colon,
      token,.rc,.rp,.semi] => do
    guard (slot field)
    return .command (.define (.value (← argument token)))
  | [.word "r",.comma,.text field,.comma,.lc,.word "writable",.colon,
      .word b,.rc,.rp,.semi] => do
    guard (slot field ∧ (b = "true" ∨ b = "false"))
    return .command (.define (.writable (b == "true")))
  | _ => none

def probeCall : Tokens → Option Item
  | [.word "new",.word "RegExp",.lp,.rp,.comma,.text msg,.comma,.decimal n,.rp,.semi] => do
    guard (label msg ∧ n ≤ 9007199254740991)
    return .firstCall n
  | [.word "Function",.lp,.text code,.rp,.lp,.rp,.comma,.text msg,.comma,
      .decimal n,.rp,.semi] => do
    guard (code = Assignments.ascii payload ∧ label msg ∧ n ≤ 9007199254740991)
    return .dynamicCall code n
  | [.word "r",.comma,.word "msg",.comma,.decimal n,.rp,.semi] => do
    guard (n ≤ 9007199254740991)
    return .inspectChoice n
  | [.word "r",.comma,.text msg,.comma,token,.rp,.semi] => do
    guard (label msg)
    return .command (.inspect (← argument token))
  | [.word pat,.comma,.text msg,.comma,.decimal n,.rp,.semi] => do
    guard (label msg ∧ n ≤ 9007199254740991)
    guard (RegExpModifier.spelling pat).isSome
    return .literalCall pat n
  | _ => none

end JsProof.Test262.RegExpInstanceStorage
