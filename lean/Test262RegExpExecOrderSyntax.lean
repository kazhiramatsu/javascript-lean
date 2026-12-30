import Test262RegExpExecOrderSteps
import Test262RegExpExecMatrixRead

/-! The helper has named parameters, distinct locals and an ordered
sequence of reads. Descriptions are pure bounded string literals.
Comparison operands and callback effects remain parameters. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)
open RegExpExecMatrix (bit signed)

inductive Item where
  | trivia | beginComment | interior | endComment
  | helper (stage : Nat)
  | beginTry | failTry | beginCatch
  | opening | closing
  | signal (pre : Option Bool) (n : Signed)
  | caught (n : Signed)
  | beforeNull (s : Text)
  | afterNull
  | beforeCheck (arg : Argument)
  | cursor (v : Operand)
  | index (n : Signed)
  | input (s : Text)
  | captures (xs : List (Option Text))
  | execute (c : Command)
  deriving Lean.ToExpr

abbrev Program := List Item

def label (s : Text) := decide (s.length ≤ 1024)

def binding : Tokens → Option Item
  | [.word "function",.word "checkExec",.lp,.word "description",.comma,.word "regex",
      .comma,.word "args",.comma,.word "obj",.rp] => some (.helper 0)
  | [.word "var",.word name,.gt,.word "obj",.dot,.word field,.semi] => do
    guard (name = field)
    match name with
    | "lastIndex" => some (.helper 1)
    | "index" => some (.helper 2)
    | "input" => some (.helper 3)
    | "indexArray" => some (.helper 4)
    | _ => none
  | [.word "var",.word "res",.gt,.word "regex",.dot,.word "exec",.dot,.word "apply",
      .lp,.word "regex",.comma,.word "args",.rp,.semi] => some (.helper 5)
  | [.word "for",.lp,.word "var",.word "i",.gt,.decimal 0,.comma,.word "sz",.gt,
      .word "indexArray",.dot,.word "length",.semi,.word "i",.word "<",.word "sz",.semi,
      .word "i",.question,.rp] => some (.helper 11)
  | [.word "var",.word "exec",.gt,.word "RegExp",.dot,.word "prototype",.dot,.word "exec",
      .semi] => some (.helper 13)
  | [.word "var",.word "r",.comma,.word "res",.comma,.word "called",.comma,
      .word "obj",.semi] => some (.helper 14)
  | _ => none

def field : Tokens → Option Item
  | [.word "Array",.dot,.word "isArray",.lp,.word "res",.rp,.comma,.word "true",.comma,
      .word "description",.sign false,.text d,.rp,.semi] =>
    if label d then some (.helper 6) else none
  | [.word recv,.dot,.word name,.comma,.word ref,.comma,.word "description",.sign false,
      .text d,.rp,.semi] => do
    guard (name = ref ∧ label d = true)
    match recv,name with
    | "regex","lastIndex" => some (.helper 7)
    | "res","index" => some (.helper 8)
    | "res","input" => some (.helper 9)
    | _,_ => none
  | [.word "res",.dot,.word "length",.comma,.word "indexArray",.dot,.word "length",
      .comma,.word "description",.sign false,.text d,.rp,.semi] =>
    if label d then some (.helper 10) else none
  | [.word "res",.lb,.word "i",.rb,.comma,.word "indexArray",.lb,.word "i",.rb,.comma,
      .word "description",.sign false,.text d,.sign false,.word "i",.sign false,
      .text e,.rp,.semi] => if label d && label e then some (.helper 12) else none
  | _ => none

def operand : Reader Operand
  | .word "obj" :: ts => some (.saved,ts)
  | ts => do
    let (n,xs) ← signed ts
    return (.number n,xs)

def same : Tokens → Option Item
  | [.word "called",.comma,.word b,.rp,.semi] => do return .execute (.sawMark (← bit b))
  | [.word "res",.comma,.word "null",.rp,.semi] => some .afterNull
  | [.word "r",.dot,.word "exec",.lp,.text s,.rp,.comma,.word "null",.rp,.semi] =>
    some (.execute (.direct (.miss s)))
  | .word "r" :: .dot :: .word "lastIndex" :: .comma :: ts => do
    let (arg,[.rp,.semi]) ← operand ts | none
    return .execute (.read arg)
  | .word "e" :: .comma :: ts => do
    let (n,[.rp,.semi]) ← signed ts | none
    return .caught n
  | ts => field ts

def receiver : Tokens → Option BadReceiver
  | [.rp,.semi,.rc,.rp,.semi] => some (.primitive .undef)
  | [.word "null",.rp,.semi,.rc,.rp,.semi] => some (.primitive .null)
  | [.text s,.rp,.semi,.rc,.rp,.semi] => some (.primitive (.text s))
  | [.word b,.rp,.semi,.rc,.rp,.semi] => do return .primitive (.flag (← bit b))
  | [.lc,.rc,.rp,.semi,.rc,.rp,.semi] => some .plain
  | [.lb,.rb,.rp,.semi,.rc,.rp,.semi] => some .array
  | [.word "Object",.dot,.word "create",.lp,.word "RegExp",.dot,.word "prototype",.rp,
      .rp,.semi,.rc,.rp,.semi] => some (.derived none)
  | [.word "Object",.dot,.word "create",.lp,.word spelling,.rp,.rp,.semi,.rc,.rp,.semi] =>
    some (.derived (some spelling))
  | ts => do
    let (n,[.rp,.semi,.rc,.rp,.semi]) ← signed ts | none
    return .primitive (.number n.value)

def throwsCall : Tokens → Option Item
  | .word "exec" :: .dot :: .word "call" :: .lp :: ts => do
    return .execute (.reject (← receiver ts))
  | [.word "r",.dot,.word "exec",.lp,.text s,.rp,.semi,.rc,.rp,.semi] =>
    some (.execute (.direct (.fails s)))
  | _ => none

end JsProof.Test262.RegExpExecOrder
