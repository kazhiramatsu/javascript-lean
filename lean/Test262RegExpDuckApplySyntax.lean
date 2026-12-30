import Test262RegExpDuckApplyCases

/-! Reuse the common class reader, numeric record grammar, strict
descriptor syntax and all the productions shared with @@search.
Reflect.apply must receive exactly [input]. No replacement argument
is silently dropped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3900000
namespace JsProof.Test262.RegExpDuckApply
open Objects
open Values (Text Number)
open StringScripts (World State)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpDuck (Instance construct Constructed constructed dispatch basePaths initial
  reflectId applyId flag FlagRead flag_read advances Advances advances_read
  Completed completed finished)
open RegExpExecMatrix (Row Signed Hook setup Prepared prepared)
open RegExpIterator (globalId)
open RegExpExec (lastKey)
open PrimitiveHome (key)
open RegExpDuck (Header heading lex)
open TypedArrayBrands (Tokens)
open RegExpExecMatrix (signed)

inductive Item where
  | trivia | part (h : Header) | table | row (r : Row) | stop
  | methods | constructors | loop (result : Bool) | receiver | assign
  | invoke | required | checkResult | checkOriginal
  | lock | test | otherwise | defineFlag | object | valueOf
  | flag (value : Bool) | mark | update (v : Signed) | returnIndex | stopObject
  | sticky | global | cursor (v : Signed)
  deriving Lean.ToExpr

def common (ts : Tokens) : Option Item :=
  match RegExpDuckSearch.statement ts with
  | some (.table "testCases") => some .table
  | some .stop => some .stop
  | some .constructors => some .constructors
  | some (.loop "testCases") => some (.loop false)
  | some (.newReceiver false) => some .receiver
  | some (.assign false) => some .assign
  | some (.check false) => some .checkOriginal
  | some .lock => some .lock
  | some .test => some .test
  | some .otherwise => some .otherwise
  | some .valueOf => some .valueOf
  | some .stopObject => some .stopObject
  | _ => none

def control : Tokens → Option Item
  | [.word "for",.lp,.word "let",.word "method",.word "of",.lb,
     .word "RegExp",.dot,.word "prototype",.lb,.word "Symbol",.dot,.word "match",.rb,.comma,
     .word "RegExp",.dot,.word "prototype",.lb,.word "Symbol",.dot,.word "replace",.rb,.rb,.rp,.lc] =>
    some .methods
  | [.word "for",.lp,.word "let",.lc,.word "regExp",.comma,.word "lastIndex",.comma,
      .word "input",.comma,.word "result",.rc,.word "of",.word "testCases",.rp,.lc] =>
    some (.loop true)
  | [.word "Reflect",.dot,.word "apply",.lp,.word "method",.comma,.word "re",.comma,
      .lb,.word "input",.rb,.rp,.semi] => some .invoke
  | [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,.word "=>",
      .word "Reflect",.dot,.word "apply",.lp,.word "method",.comma,.word "re",.comma,
      .lb,.word "input",.rb,.rp,.rp,.semi] => some .required
  | [.word "assert",.dot,.word "sameValue",.lp,.word "re",.dot,.word "lastIndex",.comma,
      .word "result",.rp,.semi] => some .checkResult
  | [.word "let",.word "called",.gt,.word "false",.semi] => some .defineFlag
  | [.word "re",.dot,.word "lastIndex",.gt,.lc] => some .object
  | [.word "assert",.dot,.word "sameValue",.lp,.word "called",.comma,.word b,.rp,.semi] => do
    return .flag (← RegExpExecMatrix.bit b)
  | [.word "called",.gt,.word "true",.semi] => some .mark
  | [.word "return",.word "lastIndex",.semi] => some .returnIndex
  | [.word "if",.lp,.word "re",.dot,.word "sticky",.rp,.lc] => some .sticky
  | [.rc,.word "else",.word "if",.lp,.word "re",.dot,.word "global",.rp,.lc] => some .global
  | ts => common ts

def command : Tokens → Option Item
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "re" :: .comma ::
      .text field :: .comma :: .lc :: .word "value" :: .colon :: rest => do
    guard (field = Assignments.ascii "lastIndex")
    let (v,[.comma,.word "writable",.colon,.word "false",.rc,.rp,.semi]) ← signed rest | none
    return .update v
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "re" :: .dot ::
      .word "lastIndex" :: .comma :: rest => do
    let (v,[.rp,.semi]) ← signed rest | none
    return .cursor v
  | ts => do
    let (r,[.comma]) ← RegExpExecMatrix.row ts | none
    return .row r

def line (s : String) : Option Item := do
  let ts ← lex s
  if ts.isEmpty then return .trivia
  match heading ts with
  | some h => some (.part h)
  | none =>
    match control ts with
    | some i => some i
    | none => command ts

end JsProof.Test262.RegExpDuckApply
