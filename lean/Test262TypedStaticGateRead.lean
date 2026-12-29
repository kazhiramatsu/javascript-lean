import Test262TypedStaticGateSyntax

/-!
Pair every throwing expression with its asserted class. The optional
counter assertion follows the last attempted call. Symbol binding
is consumed before its first use. Bare calls retain their lexical name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)

namespace Read

def argument (symbol : Bool) : Reader Argument := fun t => do
  if let some rest := take [.lb,.rb] t then return (.empty,rest)
  if let some rest := take [.lc,.rc] t then return (.record,rest)
  if symbol then
    if let some rest := take [.word "s"] t then return (.symbol,rest)
  let (x,t) ← datum t
  return (.literal x,t)

def source : Source → Parts
  | .empty => [.lb,.rb]
  | .length | .convert | .count => [.word "arrayLike"]
  | _ => [.word "iter"]

def name (receiver : String) (ctor : Ctor) : Reader Method := fun t => do
  if let .detached m := ctor then
    return (m,← take [.word m.name,.lp] t)
  let (method,t) ← word (← take [.word receiver,.dot] t)
  let m ← match method with
    | "of" => some Method.ofItems
    | "from" => some .from
    | _ => none
  if ctor = .typed then return (m,← take [.lp] t)
  let x := if ctor = .concise then "m" else "ctor"
  return (m,← take [.dot,.word "call",.lp,.word x,.comma] t)

def arguments (src : Source) (ctor : Ctor) (symbol : Bool) (method : Method) : Reader (Option Argument) :=
    fun t =>
  match method with
    | .from => do
      let t ← take (source src) t
      if src = .count then
        let (x,t) ← argument symbol (← take [.comma] t)
        return (some x,t)
      return (none,t)
    | .ofItems => do
      guard (src = .empty)
      if let .detached _ := ctor then return (none,t)
      let (x,t) ← argument false t
      return (some x,t)

def call (receiver : String) (src : Source) (ctor : Ctor) (symbol : Bool) :
    Reader Call := fun t => do
  let (test,t) ←
    if let some t := take (raises "Test262Error") t then some (true,t)
    else do pure (false,← take (raises "TypeError") t)
  let (method,t) ← name receiver ctor t
  let (x,t) ← arguments src ctor symbol method t
  return (⟨method,x,test⟩,← finish (← take [.rp,.semi,.rc] t))

def declare : Parts :=
  binding "s" ++ [.word "Symbol",.lp,.str (ascii "1"),.rp,.semi]

def calls (receiver : String) (src : Source) (ctor : Ctor) (symbol : Bool) :
    Nat → Reader (List Call)
  | 0,_ => none
  | n+1,t => do
    let extra := take declare t
    if extra.isSome then guard (!symbol && decide (src = .count))
    let seen := symbol || extra.isSome
    let some (x,t') := call receiver src ctor seen (extra.getD t) | return ([],t)
    let (xs,t) ← calls receiver src ctor seen n t'
    return (x::xs,t)

def count (src : Source) (ctor : Ctor) : Reader (Option Nat) := fun t => do
  if src ≠ .count ∧ ctor ≠ .throwing then return (none,t)
  let slot := if src = .count then "getIterator" else "called"
  let (n,t) ← nat (← take (same ++ [.word slot,.comma]) t)
  return (some n,← finish t)

def program : Reader Program := fun t => do
  let ((src,concise),t) ← setup t
  let (fam,t) ← start t
  let receiver := if fam.isSome then "TA" else "TypedArray"
  let (c,t) ← ctor receiver src concise t
  let (xs,t) ← calls receiver src c false 9 t
  guard (!xs.isEmpty && (decide (src = .count) || decide (xs.length = 1)))
  let (n,t) ← count src c t
  return (⟨fam,src,c,xs,n⟩,← take (if fam.isSome then ending else []) t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.program t | none
  return p
end JsProof.Test262.TypedStaticGate
