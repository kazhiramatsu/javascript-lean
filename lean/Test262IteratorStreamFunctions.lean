import Test262IteratorStreamOperands

/-!
An ordinary callback may test its bound this. Arrow bodies never
observe this. Switch clauses either jump out via break or return
a value. The only admitted default clause throws a fresh Error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

namespace Read
open IteratorTrace.Read (increment)
open IteratorPlan.Read (optional)

def defaultCase (t : Tokens) : Option Tokens := do
  take [.rc] (← raises (← take [.word "default",.colon] t))

def arms : Nat → Reader (List Arm)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := defaultCase t then return ([],t)
    let (key,t) ← text (← take [.word "case"] t)
    let t ← take [.colon] t
    -- A final empty label enters the default throwing body.
    if let some t := defaultCase t then return ([⟨key,[],none,.raise⟩],t)
    let (tests,t) ← checks 5 t
    let (x,t) := optional increment t
    let (last,t) ← if let some t := take [.word "break",.semi] t then
      some (End.pass,t) else ending t
    let (rest,t) ← arms n t
    return (⟨key,tests,x,last⟩::rest,t)

def branches : Reader (String × List Arm) := fun t => do
  let (v,t) ← named (← take [.word "switch",.lp] t)
  let (xs,t) ← arms 10 (← take [.rp,.lc] t)
  return ((v,xs),t)

def blockBody (ordinary : Bool) (params : List String) : Reader Callback := fun t => do
  let (receiver,t) := optional expectedThis t
  guard (ordinary || receiver.isNone)
  let (switch,t) := optional branches t
  let (x,t) := optional increment t
  let (last,t) := optional ending t
  return (⟨params,receiver,switch,x,last.getD .pass⟩,← take [.rc] t)

def params : Reader (List String) := fun t => do
  if let some t := take [.lp] t then
    let (xs,t) ← commaList named .rp 4 t
    guard (decide (xs.eraseDups.length = xs.length))
    return (xs,t)
  let (x,t) ← named t
  return ([x],t)

def callback : Reader Callback := fun t => do
  if let some t := take [.word "function"] t then
    guard ((take [.lp] t).isSome)
    let (args,t) ← params t
    blockBody true args (← take [.lc] t)
  else
    let (args,t) ← params t
    let t ← take [.arrow] t
    if let some t := take [.lc] t then blockBody false args t
    else
      let (e,t) ← term t
      return ({params := args,exit := .give e},t)

def limit : Reader Number := fun t => do
  if let some t := take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] t then
    return (.ofNat 9007199254740991,t)
  KeyedTable.Read.number t

def args (m : Method) : Reader Argument := fun t => do
  match m with
  | .drop | .take =>
    let (x,t) ← limit t
    return (.limit x,← take [.rp] t)
  | .toArray => return (.none,← take [.rp] t)
  | _ =>
    let (f,t) ← callback t
    if let some t := take [.comma] t then
      guard (decide (m = .reduce))
      let (v,t) ← leaf t
      return (.callback f (some v),← take [.rp] t)
    return (.callback f none,← take [.rp] t)

def call : Reader Call := fun t => do
  let (x,t) ← word (← take [.dot] t)
  let t ← take [.lp] t
  if x == "next" then return (.request .next,← take [.rp] t)
  if x == "return" then return (.request .leave,← take [.rp] t)
  let m ← Method.ofName x
  let (a,t) ← args m t
  return (.invoke m a,t)

def calls : Nat → Reader (List Call)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (c,t) := call t | return ([],t)
    let (cs,t) ← calls n t
    return (c::cs,t)

def base : Reader Base := fun t => do
  if let some t := take [.word "function",.lp,.rp,.lc,.word "return",.word "this",
      .semi,.rc,.dot,.word "call",.lp,.word "undefined",.rp] t then return (.thisCall,t)
  if let some t := take [.word "g",.lp,.rp] t then return (.generator,t)
  if let some (s,t) := iife t then return (.iife s,t)
  if let some t := take [.lc,.rc] t then return (.fresh,t)
  if let some (xs,t) := list datum t then
    let t ← take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp] t
    return (.arrayIterator xs,t)
  if let some (v,t) := datum t then return (.constant v,t)
  let (name,t) ← named t
  return (.reference name,t)

def expr : Reader Expr := fun t => do
  let (x,t) ← base t
  let (cs,t) ← calls 8 t
  return (⟨x,cs⟩,t)

end Read
end JsProof.Test262.IteratorStream
