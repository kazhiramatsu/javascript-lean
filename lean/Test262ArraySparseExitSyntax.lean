import Test262ArrayReserveSyntax

/-!
Decimal keys in property syntax and assertions are exact up to the
safe integer limit. A quoted key is kept as text, including any leading zero.
Distinguish the expected getter from poisoned positions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseExit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySearch (truncate toLength limit)

abbrev Tokens := Lex.Tokens
def lexAll := ArrayReserve.lexAll

inductive Method where
  | flip | prepend
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.error : Method → String
  | .flip => "StopReverse"
  | .prepend => "StopUnshift"

inductive Field where
  | data (s : Text)
  | getter
  | poison (message : Text)
  deriving Repr, Lean.ToExpr

abbrev Entries := List (Key × Field)

structure Start where
  method : Method
  fields : Entries
  size : Size
  deriving Repr, Lean.ToExpr

inductive Probe where
  | length (s : Size)
  | value (k : Key) (s : Text)
  | has (k : Key) (present : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  init : Start
  checks : List Probe
  deriving Repr, Lean.ToExpr

namespace Read

def property : Reader Key
  | ⟨.decimal n,_,_⟩::t => do
    guard (n ≤ limit)
    return (indexKey n,t)
  | t => do
    let (s,t) ← text t
    guard (!s.isEmpty && s.all (fun d => 48 ≤ d && d ≤ 57))
    return (.string s,t)

def thrown : Tokens → Option Tokens
  | ⟨.word "throw",_,_⟩::⟨.word "new",_,false⟩::t => some t
  | _ => none

def field (m : Method) : Reader (Key × Field) := fun t => do
  if let some t := take [.word "get"] t then
    let (k,t) ← property t
    let t ← thrown (← take [.lp,.rp,.lc] t)
    if let some t := take [.word m.error,.lp,.rp,.semi,.rc] t then return ((k,.getter),t)
    let (s,t) ← text (← take [.word "Test262Error",.lp] t)
    return ((k,.poison s),← take [.rp,.semi,.rc] t)
  let (k,t) ← property t
  let (s,t) ← text (← take [.colon] t)
  return ((k,.data s),t)

def power : Reader Size := fun t => do
  let (s,t) ← ArrayReserve.Read.power t
  guard (s.power == 53)
  return (s,t)

def fields (m : Method) : Nat → Reader (Entries × Size)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.word "length",.colon] t then
      let (s,t) ← power t
      let t := (take [.comma] t).getD t
      return (([],s),← take [.rc,.semi] t)
    let (p,t) ← field m t
    let ((fs,s),t) ← fields m n (← take [.comma] t)
    guard (!fs.any fun f => decide (p.1 = f.1))
    return ((p::fs,s),t)

def start : Reader Start := fun t => do
  let (x,t) ← word (← take [.word "function"] t)
  let m ← (match x with
    | "StopReverse" => some Method.flip
    | "StopUnshift" => some Method.prepend
    | _ => none)
  let t ← take [.lp,.rp,.lc,.rc] t
  let ((fs,s),t) ← fields m 15 (← take [.lc] (← take (binding "arrayLike") t))
  return (⟨m,fs,s⟩,t)

end Read
end JsProof.Test262.ArraySparseExit
