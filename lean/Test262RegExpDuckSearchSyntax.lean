import Test262RegExpDuckClass
import Test262RegExpDuckSearchCases

/-! Stage one decodes each literal independently of the expectation.
Names in the class, the destructuring and all callback bodies are
bound by the closed Script grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuckSearch
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpDuck (Instance construct Constructed constructed advances Advances advances_read
  Completed completed finished dispatch searchPaths)
open RegExpExecMatrix (setup Prepared prepared)
open RegExpMatchReject (put written)
open RegExpDuck (Header heading lex)
open TypedArrayBrands (Tokens)

inductive Item where
  | trivia | part (h : Header) | table (name : String)
  | row (r : Row) | stop | append | constructors
  | loop (name : String) | newReceiver (native : Bool)
  | assign (bad : Bool) | check (bad : Bool) | invoke | required
  | lock | test | otherwise | poison | valueOf | fail | stopObject
  deriving Lean.ToExpr

def record : Tokens → Option Item
  | .lc :: .word "regExp" :: .colon :: .word raw :: .comma ::
      .word "lastIndex" :: .colon :: rest => do
    let p ← RegExpModifier.spelling raw
    let [c] := p.pattern | none
    guard (RegExpCell.plain c && (p.code == [] || p.code == [103] || p.code == [121] ||
      p.code == [103,121] || p.code == [121,103]))
    let (cursor,[.comma,.word "input",.colon,.text s,.rc,.comma]) ←
      RegExpExecMatrix.signed rest | none
    return .row ⟨⟨p,false⟩,cursor,s⟩
  | _ => none

def binding : String → Option Bool
  | "lastIndex" => some false
  | "badIndex" => some true
  | _ => none

def statement : Tokens → Option Item
  | [.word "const",.word table,.gt,.lb] => some (.table table)
  | [.rb,.semi] => some .stop
  | [.word "const",.word "testCases",.gt,.lb,.word "...",.word "testCasesNotPositiveZero",
      .comma,.word "...",.word "testCasesPositiveZero",.rb,.semi] => some .append
  | [.word "for",.lp,.word "let",.word "Constructor",.word "of",.lb,.word "RegExp",.comma,
      .word "DuckRegExp",.rb,.rp,.lc] => some .constructors
  | [.word "for",.lp,.word "let",.lc,.word "regExp",.comma,.word "lastIndex",.comma,
      .word "input",.rc,.word "of",.word name,.rp,.lc] => some (.loop name)
  | [.word "let",.word "re",.gt,.word "new",.word "Constructor",.lp,.word "regExp",.rp,.semi] =>
    some (.newReceiver false)
  | [.word "let",.word "re",.gt,.word "new",.word "RegExp",.lp,.word "regExp",.rp,.semi] =>
    some (.newReceiver true)
  | [.word "re",.dot,.word "lastIndex",.gt,.word name,.semi] =>
    (binding name).map Item.assign
  | [.word "assert",.dot,.word "sameValue",.lp,.word "re",.dot,.word "lastIndex",.comma,
      .word name,.rp,.semi] => (binding name).map Item.check
  | [.word "re",.lb,.word "Symbol",.dot,.word "search",.rb,.lp,.word "input",.rp,.semi] =>
    some .invoke
  | [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,.word "=>",
      .word "re",.lb,.word "Symbol",.dot,.word "search",.rb,.lp,.word "input",.rp,.rp,.semi] =>
    some .required
  | [.word "Object",.dot,.word "defineProperty",.lp,.word "re",.comma,.text slot,.comma,
      .lc,.word "value",.colon,.word "lastIndex",.comma,.word "writable",.colon,
      .word "false",.rc,.rp,.semi] =>
    if slot = Assignments.ascii "lastIndex" then some .lock else none
  | [.word "if",.lp,.word "re",.dot,.word "global",.word "||",.word "re",.dot,
      .word "sticky",.rp,.lc] => some .test
  | [.rc,.word "else",.lc] => some .otherwise
  | [.word "let",.word "badIndex",.gt,.lc] => some .poison
  | [.word "valueOf",.lp,.rp,.lc] => some .valueOf
  | [.word "assert",.dot,.word "sameValue",.lp,.word "false",.comma,.word "true",.rp,.semi] =>
    some .fail
  | [.rc,.semi] => some .stopObject
  | rest => record rest

def line (s : String) : Option Item := do
  let ts ← lex s
  if ts.isEmpty then return .trivia
  match heading ts with
  | some h => some (.part h)
  | none => statement ts

end JsProof.Test262.RegExpDuckSearch
