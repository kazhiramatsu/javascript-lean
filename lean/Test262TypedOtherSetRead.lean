import Test262TypedOtherSetReadTarget

/-!
Separate Receiver setup, assignment syntax, target reads and destination
observations. The key is bound once per trial. A loop variable is never
in scope in the trailing statements. Proxy counters must be reset before
creating the proxy. Strict assignment expects an exact directive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)
open TypedCallback (Parts)
open TypedCallback.Read (same raises nat)
namespace Read

def assignment (loop : Bool) : Reader Index := fun t => do
  let (k,t) ← literal loop (← take [.word "receiver",.lb] t)
  return (k,← take [.rb,.eq,.word "value",.semi] t)

def command (loop big : Bool) : Reader (Command × Index × Bool) := fun t => do
  if let some (k,t) := assignment loop t then return ((.assign,k,false),t)
  if let some t := take (raises "TypeError" ++ [.str (ascii "use strict"),.semi]) t then
    let (k,t) ← assignment loop t
    return ((.strictFailure,k,false),← finish loop (← take [.rc] t))
  let t ← take [.word "assert",.lp] t
  let deny := (take [.bang] t).isSome
  let t ← take (if deny then [.bang] else []) t
  let (k,t) ← literal loop (← take [.word "Reflect",.dot,.word "set",.lp,.word "target",.comma] t)
  let t ← take [.comma] t
  let box := (take (wrapper big) t).isSome
  let t ← take (if box then wrapper big else [.word "value"]) t
  return ((.reflect (!deny),k,box),← finish loop (← take [.comma,.word "receiver",.rp] t))

def bracket (loop : Bool) (k : Index) (name : String) :=
  same ++ [.word name,.lb] ++ field loop k ++ [.rb,.comma]

def absent (loop : Bool) (k : Index) (name : String) (t : Tokens) : Option Tokens := do
  finish loop (← take ([.word "assert",.lp,.bang,.word name,.dot,.word "hasOwnProperty",.lp] ++
    field loop k ++ [.rp]) t)

def seen (loop big : Bool) (k : Index) : Reader Bool := fun t => do
  if let some t := absent loop k "target" t then return (false,t)
  return (true,← finish loop (← take (bracket loop k "target" ++ scalarLit big 0) t))

def observed (loop big helper : Bool) (k : Index) : Reader Observation := fun t => do
  if let some t := absent loop k "receiver" t then return (.absent,t)
  let t ← take (bracket loop k "receiver") t
  if let some t := take [.word "value"] t then return (.same,← finish loop t)
  if let some t := take (scalarLit big 1) t then return (.one,← finish loop t)
  if big then return (.two,← finish loop (← take [.bigint 2] t))
  guard helper
  let t ← take ([.word "coerceValue",.lp] ++ wrapper false ++ [.rp]) t
  return (.converted,← finish loop t)

def counter (loop : Bool) (fields : Parts) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← nat (← take (same ++ fields ++ [.comma]) t)
  return (n,← finish loop t)

def side (loop : Bool) (recipient : Recipient) : Reader (Option Nat) := fun t => do
  match recipient with
  | .property .proxy =>
    let (n,t) ← counter loop [.word "proxyTrapCalls"] t
    return (some n,t)
  | .property .array =>
    let (n,t) ← counter loop [.word "receiver",.dot,.word "length"] t
    return (some n,t)
  | _ => return (none,t)

def trial (loop big helper : Bool) : Reader Trial := fun t => do
  let reset := (take proxyInit t).isSome
  let t ← take (if reset then proxyInit else []) t
  let (two,t) ← make big 0 (← take [.word "target",.eq] t)
  let ((receiver,chosen),t) ← destination loop big reset t
  let ((cmd,k,box),t) ← command loop big t
  guard (chosen = none ∨ chosen = some k)
  let (present,t) ← seen loop big k t
  let (o,t) ← observed loop big helper k t
  let (extra,t) ← side loop receiver t
  return (⟨two,k,receiver,box,cmd,present,o,extra⟩,t)

def trials (loop big helper : Bool) : Nat → Reader (List Trial)
  | 0,_ => none
  | n+1,t => do
    if let some (first,t) := trial loop big helper t then
      let (later,t) ← trials loop big helper n t
      return (first::later,t)
    return ([],t)

def tail (big helper : Bool) (t : Tokens) : Option (List Trial × Tokens) := do
  let t ← take [.rc,.rp,.semi] t
  trials false big helper 12 t

def ending : Parts := [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]

end Read

def parse (ts : Tokens) : Option Program := do
  let ((big,helper),t) ← Read.start ts
  let loop := (take Read.loopHead t).isSome
  let t ← Read.setup loop (← take (if loop then Read.loopHead else []) t)
  let (steps,t) ← Read.trials loop big helper 12 t
  guard (!steps.isEmpty)
  let t ← take (Read.cleanup loop) t
  let (outside,t) ← (if loop then Read.tail big helper t else some ([],t))
  let (count,[]) ← Read.counter false [.word "valueOfCalls"] (← take Read.ending t) | none
  return ⟨big,loop,steps,outside,count⟩
end JsProof.Test262.TypedOtherSet
