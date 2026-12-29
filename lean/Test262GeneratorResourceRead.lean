import Test262GeneratorResourceFrame
import Test262KeyedScan

/-!
Closed positive Script grammar for a synchronous or asynchronous
generator. The awaited promise is the very capability released by
the client. Reject intervening statements and restricted line breaks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

namespace Read
open KeyedTable.Read (Reader take word text datum label)

def tight : Tokens → Option Tokens
  | t@(⟨_,_,false⟩::_) => some t
  | _ => none

def boolean : Reader Bool := fun t => do
  let (.flag b,t) ← datum t | none
  return (b,t)

/-- The well-known symbol and the method of AsyncDisposableStack
have different names. The latter is Resources.Kind.dispose. -/
def symbolName : Resources.Kind → String
  | .sync => "dispose"
  | .async => "asyncDispose"

def resource : Reader (Resources.Kind × Bool × Bool) := fun t => do
  let t ← take [.word "var",.word "resource",.eq,.lc,.word "disposed",.colon] t
  let (start,t) ← boolean t
  let t ← take [.comma] t
  let (k,t) ← match take [.word "async"] t with
    | none => some (Resources.Kind.sync,t)
    | some t => do pure (.async,← tight t)
  let t ← take [.lb,.word "Symbol",.dot,.word (symbolName k),.rb,.lp,.rp,.lc,
    .word "this",.dot,.word "disposed",.eq] t
  let (v,t) ← boolean t
  return ((k,start,v),← take [.semi,.rc,.rc,.semi] t)

def release (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "releaseF",.semi,.word "var",.word "suspendFPromise",.eq,
    .word "new",.word "Promise",.lp,.word "function",.lp,.word "resolve",.rp,.lc,
    .word "releaseF",.eq,.word "resolve",.semi,.rc,.rp,.semi,.word "async"] t
  tight t

def functionBody (asynchronous : Bool) : Reader Resources.Kind := fun t => do
  let t ← take [.word "function",.word "*",.word "f",.lp,.rp,.lc] t
  let (kind,t) ← match take [.word "await"] t with
    | none => some (Resources.Kind.sync,t)
    | some t => do guard asynchronous; pure (.async,← tight t)
  let t ← tight (← take [.word "using"] t)
  let t ← take [.word "_",.eq,.word "resource",.semi,.word "yield",.semi] t
  let t ← if asynchronous then take [.word "await",.word "suspendFPromise",.semi] t else some t
  return (kind,← take [.rc,.word "var",.word "g",.eq,.word "f",.lp,.rp,.semi] t)

def mark (name : String) :=
  take [.word "var",.word name,.eq,.word "resource",.dot,.word "disposed",.semi]

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def expected : Reader Bool := fun t => do
  let (b,t) ← boolean (← take [.comma] t)
  return (b,← take [.semi] (← label t))

def check (name : String) : Reader Bool := fun t => do
  expected (← take [.word name] (← same t))

def pull := take [.word "g",.dot,.word "next",.lp,.rp]

def first := "wasDisposedBeforeGeneratorStarted"
def middle := "wasDisposedWhileSuspended"
def last := "isDisposedAfterGeneratorCompleted"

def syncTail (t : Tokens) : Option (Option Bool × List Bool) := do
  let t ← take [.semi] (← pull (← mark first t))
  let t ← same (← mark middle t)
  let (done,t) ← expected (← take [.dot,.word "done"] (← pull t))
  let (a,t) ← check first (← mark last t)
  let (b,t) ← check middle t
  let (c,[]) ← check last t | none
  return (some done,[a,b,c])

def before := "wasDisposedBeforeAsyncGeneratorStarted"
def atYield := "wasDisposedWhileSuspendedForYield"
def atAwait := "wasDisposedWhileSuspendedForAwait"
def after := "isDisposedAfterCompleted"

def asyncTail (t : Tokens) : Option (Option Bool × List Bool) := do
  let t ← take [.word "await"] (← mark before t)
  let t ← mark atYield (← take [.semi] (← pull t))
  let t ← take [.word "var",.word "nextPromise",.eq] t
  let t ← mark atAwait (← take [.semi] (← pull t))
  let t ← take [.word "releaseF",.lp,.rp,.semi,.word "await",.word "nextPromise",.semi] t
  let (a,t) ← check before (← mark after t)
  let (b,t) ← check atYield t
  let (c,t) ← check atAwait t
  let (d,t) ← check after t
  let [] ← take [.rc,.rp,.semi] t | none
  return (none,[a,b,c,d])

def start (t : Tokens) : Option Tokens := do
  let t ← tight (← take [.word "asyncTest",.lp,.word "async"] t)
  take [.word "function",.lp,.rp,.lc] t

theorem no_split (t : Tokens) (k i) : tight (⟨k,i,true⟩::t) = none := rfl
end Read

def parse (t : Tokens) : Option Program := do
  let head := Read.start t
  let ((symbol,b,v),t) ← Read.resource (head.getD t)
  let t ← if head.isSome then Read.release t else some t
  let (k,t) ← Read.functionBody head.isSome t
  let (done,values) ← if head.isSome then Read.asyncTail t else Read.syncTail t
  return ⟨head.isSome,k,symbol,b,v,done,values⟩
end JsProof.Test262.GeneratorResource
