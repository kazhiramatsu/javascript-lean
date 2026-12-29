import Test262TypedImmutableSetSyntax

/-!
Parse an ordinary receiver with two writable overrides and a list
of writes. Restrict Number keys to literal indices with checked decimal
rendering and string keys to verified canonical spellings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish same)
open Assignments (ascii)

open TypedImmutableGate.Read (head compare construct unchanged onlyImmutable dense)

namespace Read

def start : Reader Piece := fun t => do
  let t ← take [.lb,.rb,.semi] (← take (binding "calls") (← head t))
  let (xs,t) ← construct (← take (binding "ta") t)
  return (.start xs,t)

def property (s : Text) := take [.str s,.colon,.lc,.word "writable",.colon,.word "true",.rc]

def create (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "create",.lp,.word "ta",.comma,.lc]
    (← take (binding "receiver") t)
  let t ← property [51] (← take [.comma] (← property [50] t))
  take [.rc,.rp,.semi] t

def codes : List Code :=
  [.first,.second,.ten,.minusZero,.negative,.fraction,.large,.smallest,.largest,.infinity,.nan]

def spyCall (name : String) := take [.word "makeSpy",.lp,.word "calls",.comma,.str (ascii name),
  .comma,.str [48],.rp]

def input : Reader Input := fun t => do
  if let some (s,t) := text t then
    let k ← codes.find? (fun k => decide (s = k.units))
    guard (s = k.units)
    return (.string k,t)
  if let some (n,t) := TypedCallback.Read.nat t then
    let k ← codes.find? (fun k => decide (k.numeric = some n))
    guard (k.numeric = some n)
    return (.number k,t)
  return (.spy,← spyCall "key" t)

def argument : Reader Argument := fun t => do
  if let some (s,t) := text t then return (.text s,t)
  if let some t := take [.word "ta",.lb,.decimal 0,.rb] t then return (.first,t)
  return (.spy,← spyCall "value" t)

def row : Reader Row := fun t => do
  let (k,t) ← input (← take [.lb] t)
  let (v,t) ← argument (← take [.comma] t)
  return (⟨k,v⟩,← take [.rb] t)

def rows : Nat → Reader (List Row)
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← row t
    if let some t := take [.rb,.semi] t then return ([r],t)
    let (rs,t) ← rows n (← take [.comma] t)
    return (r::rs,t)

def entries : Reader Piece := fun t => do
  let (chain,t) := match create t with | some ts => (true,ts) | none => (false,t)
  let (rows,t) ← rows 32 (← take [.lb] (← take (binding "badEntries") t))
  return (.entries chain rows,t)

def post : Tokens → Option Tokens
  | ⟨.word "++",_,false⟩::t => take [.rp,.lc] t
  | _ => none

def forRows (table : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.decimal 0,.semi] t
  post (← take [.word "i",.word "<",.word table,.dot,.word "length",.semi,.word "i"] t)

def letCell (table name : String) (n : Nat) (t : Tokens) : Option Tokens := do
  take [.word table,.lb,.word "i",.rb,.lb,.decimal n,.rb,.semi] (← take (binding name) t)

def probe (name : String) := take [.word "unloggedHasOwn",.lp,.word name,.comma,.word "key",
  .comma,.word "calls",.rp]

def sourceLabel (t : Tokens) : Option Tokens := do
  let t ← take [.str [91],.plus,.word "repr",.lp,.word "key",.rp,.plus,.str [44,32]]
    (← take (binding "entryRepr") t)
  let t ← take [.plus,.word "repr",.lp,.word "value",.rp,.plus,.str [93],.semi] t
  let (_,t) ← text (← take (binding "label") t)
  take [.plus,.word "entryRepr",.semi] t

def msg (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma] t)
  take [.plus,.word "label",.rp,.semi] t

def invoke (name : String) (t : Tokens) : Option Tokens := do
  let t ← take same (← take [.word "if",.lp,.word "hasReflectSet",.rp,.lc] t)
  take [.word "Reflect",.dot,.word "set",.lp,.word name,.comma,.word "key",.comma,
    .word "value"] t

def assignment (name : String) := take [.word name,.lb,.word "key",.rb,.eq,.word "value",.semi]

def assign (chain : Bool) : Reader Bool := fun t => do
  let name := if chain then "receiver" else "ta"
  if let some t := take (raises "TypeError") t then
    return (true,← msg (← take [.rc] (← assignment name t)))
  return (false,← assignment name t)

def loop : Reader Piece := fun t => do
  let t ← letCell "badEntries" "key" 0 (← forRows "badEntries" t)
  let t ← letCell "badEntries" "value" 1 t
  let t ← probe "ta" (← take (binding "hasKey") t)
  let t ← invoke "ta" (← sourceLabel (← take [.semi] t))
  let (chain,t) := match take [.comma,.word "receiver"] t with
    | some ts => (true,ts)
    | none => (false,t)
  let t ← msg (← take [.rp,.comma,.word "false"] t)
  let (strict,t) ← assign chain (← take [.rc] t)
  let t ← probe "ta" (← take same t)
  let t ← msg (← take [.comma,.word "hasKey"] t)
  let t ← if chain then do
    let t ← probe "receiver" (← take same t)
    msg (← take [.comma,.word "false"] t)
    else some t
  return (.loop chain strict,← take [.rc] t)

end Read
end JsProof.Test262.TypedImmutableSet
