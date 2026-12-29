import Test262TypedOtherSetLex
import Test262TypedOtherSetReady

/-!
Strict token forms for the index binding, poisoned prototype and
constructors. Diagnostic concatenations only inspect the current
primitive key. No calls or property reads in assertion messages.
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

def scalarLit (big : Bool) (n : Nat) : Parts :=
  if big then [.bigint (.ofNat n)] else [.decimal n]

def rawValue (big : Bool) : Parts :=
  if big then [.bigint 2] else [.fraction 23 (-1)]

def wrapper (big : Bool) : Parts :=
  if big then [.word "Object",.lp,.bigint 2,.rp]
  else [.word "new",.word "Number",.lp,.fraction 23 (-1),.rp]

def field (loop : Bool) (k : Index) : Parts :=
  if loop then [.word "key"] else if k = .zero then [.decimal 0] else [.decimal 1]

def literal (loop : Bool) : Reader Index := fun t => do
  if loop then return (.zero,← take [.word "key"] t)
  if let some t := take [.decimal 0] t then return (.zero,t)
  return (.one,← take [.decimal 1] t)

def message (loop : Bool) (t : Tokens) : Option Tokens := do
  let (_,t) ← text t
  if loop then
    if let some t := take [.plus,.word "key",.plus] t then
      let (_,t) ← text t
      if let some t := take [.plus,.word "key",.plus] t then
        return (← text t).2
      return t
  return t

def finish (loop : Bool) (t : Tokens) : Option Tokens := do
  if let some t := take [.comma] t then return ← take [.rp,.semi] (← message loop t)
  take [.rp,.semi] t

def poison (loop : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp] t
  let t ← take (if loop then [.word "key",.plus] else []) t
  let (_,t) ← text t
  take [.rp,.semi,.rc] t

def ctor : Parts := [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb]

def make (big : Bool) (n : Nat) : Reader Bool := fun t => do
  let t ← take (ctor ++ scalarLit big n) t
  if let some t := take [.rb,.rp,.rp,.semi] t then return (false,t)
  return (true,← take ([.comma] ++ scalarLit big n ++ [.rb,.rp,.rp,.semi]) t)

def counters : Parts :=
  [.word "var",.word "valueOfCalls",.eq,.decimal 0,.semi,
   .word "var",.word "value",.eq,.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,
   .word "++",.word "valueOfCalls",.semi,.word "return"]

def coerce : Parts :=
  [.word "function",.word "coerceValue",.lp,.word "value",.rp,.lc,.word "return"] ++
    ctor ++ [.word "value",.rb,.rp,.rp,.lb,.decimal 0,.rb,.semi,.rc]

def start : Reader (Bool × Bool) := fun t => do
  let t ← take counters t
  let big := (take (rawValue true) t).isSome
  let t ← take (rawValue big ++ [.semi,.rc,.comma,.rc,.semi]) t
  let (f,t) ← TypedCallback.Read.family t
  guard (f = family big)
  let has := (take coerce t).isSome
  guard (!has || !big)
  let t ← take (if has then coerce else []) t
  return ((big,has),← take [.word "var",.word "target",.comma,.word "receiver",.semi] t)

def loopHead : Parts :=
  [.lb,.decimal 1,.comma,.fraction 15 (-1),.comma,.minus,.decimal 1,.rb,
    .dot,.word "forEach",.lp,.word "function",.lp,.word "key",.rp,.lc]

def define : Parts := [.word "Object",.dot,.word "defineProperty",.lp]
def prototype : Parts := [.word "TA",.dot,.word "prototype"]
def setter : Parts :=
  [.comma,.word "set",.colon,.word "function",.lp,.word "_v",.rp,.lc]
def config : Parts := [.comma,.word "configurable",.colon,.word "true",.comma,.rc,.rp,.semi]

def setup (loop : Bool) (t : Tokens) : Option Tokens := do
  let t ← take (define ++ prototype ++ [.comma] ++ field loop .zero ++
    [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc]) t
  let t ← poison loop t
  let t ← poison loop (← take setter t)
  take config t

def cleanup (loop : Bool) : Parts :=
  [.word "assert",.lp,.word "delete"] ++ prototype ++ [.lb] ++ field loop .zero ++ [.rb,.rp,.semi]

def trap : Parts :=
  [.word "new",.word "Proxy",.lp,.word "Object",.dot,.word "create",.lp,.word "target",.rp,
   .comma,.lc,.word "defineProperty",.lp,.word "_target",.comma,.word "key",.comma,
   .word "desc",.rp,.lc,.word "++",.word "proxyTrapCalls",.semi] ++ define ++
  [.word "_target",.comma,.word "key",.comma,.word "desc",.rp,.semi,.word "return",
   .word "true",.semi,.rc,.comma,.rc,.rp,.semi]

def proxyInit : Parts := [.word "var",.word "proxyTrapCalls",.eq,.decimal 0,.semi]

def property (loop big : Bool) : Reader (Place × Index) := fun t => do
  let t ← take (define ++ [.lc,.rc,.comma]) t
  let (k,t) ← literal loop t
  if let some t := take ([.comma,.lc,.word "value",.colon] ++ scalarLit big 1) t then
    return ((.fixed,k),← take [.comma,.word "writable",.colon,.word "false",.comma,
      .word "configurable",.colon,.word "true",.rc,.rp,.semi] t)
  let t ← take ([.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"]
    ++ scalarLit big 1 ++ [.semi,.rc] ++ setter) t
  return ((.accessor false,k),← take config (← poison loop t))

def accessor (big : Bool) (t : Tokens) : Option Tokens := do
  let t ← take ([.lc,.word "get",.decimal 0,.lp,.rp,.lc,.word "return"] ++ scalarLit big 1 ++
    [.semi,.rc,.comma,.word "set",.decimal 0,.lp,.word "_v",.rp,.lc]) t
  take [.comma,.rc,.semi] (← poison false t)

def child : Parts := [.word "Object",.dot,.word "create",.lp,.word "target",.rp]
def prevent : Parts := [.word "Object",.dot,.word "preventExtensions",.lp]
def inheritFrom (parts : Parts) : Parts := [.word "Object",.dot,.word "setPrototypeOf",.lp] ++
   parts ++ [.comma,.word "target",.rp,.semi]

def destination (loop big reset : Bool) : Reader (Recipient × Option Index) := fun t => do
  let t ← take [.word "receiver",.eq] t
  if reset then return ((.property .proxy,none),← take trap t)
  if let some t := take (child ++ [.semi]) t then return ((.property .child,none),t)
  if let some t := take (prevent ++ child ++ [.rp,.semi]) t then
    return ((.property .limited,none),t)
  if let some t := take (inheritFrom [.lb,.rb]) t then return ((.property .array,none),t)
  if let some t := take (inheritFrom [.word "new",.word "String",.lp,.str [],.rp]) t then
    return ((.property .string,none),t)
  if let some t := take [.lc,.rc,.semi] t then return ((.property .plain,none),t)
  if let some t := take (prevent ++ [.lc,.rc,.rp,.semi]) t then return ((.property .closed,none),t)
  if let some (two,t) := make big 1 t then return ((.typed two,none),t)
  if !loop then
    if let some t := accessor big t then return ((.property (.accessor true),some .zero),t)
  let ((p,k),t) ← property loop big t
  return ((.property p,some k),t)
end Read
end JsProof.Test262.TypedOtherSet
