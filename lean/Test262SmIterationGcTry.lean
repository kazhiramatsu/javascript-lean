import Test262SmIterationGcHarness

/-!
Read every trial and its invocation. Calls with fresh sentinel objects have distinct identities even when they use the same constructor. A caught object used as the yield operand is compared by identity. The shared protection combinator restores normal completions and replaces abrupt ones.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open SmGeneratorSyntax (directive)

inductive Variant where
  | handler | cleanup | nested
  deriving Lean.ToExpr, Repr, DecidableEq

def Variant.name : Variant → String
  | .handler => "TestTryCatch"
  | .cleanup => "TestTryFinally"
  | .nested => "TestNestedTry"

def Variant.extra : Variant → Bool
  | .handler => false
  | _ => true

def caughtBody (v : V) : Body :=
  (Flow.yieldValue v).protect (some Flow.yieldValue) halt

def Variant.body : Variant → Body
  | .handler => sequence [num 1] ((caughtBody (num 2)).followedBy (Flow.yieldValue (num 3)))
  | .cleanup =>
    let guarded := (Flow.yieldValue (num 2)).protect none (Flow.yieldValue (num 3))
    sequence [num 1] (guarded.followedBy (Flow.yieldValue (num 4)))
  | .nested =>
    let guarded := sequence [num 1] ((caughtBody (num 2)).followedBy (Flow.yieldValue (num 3)))
    (guarded.protect none (Flow.yieldValue (num 4))).followedBy (Flow.yieldValue (num 5))

theorem saved (e : Nat) (outer : V) :
    ∃ k, Step ⟨.start (caughtBody outer),0⟩ (.next .undef) (.result outer false) ⟨.paused k,0⟩ ∧
      ∃ f, Step ⟨.paused k,0⟩ (.raise e) (.result (.object e) false) ⟨.paused f,0⟩ := by
  refine ⟨_,step_iff.mp rfl,_,step_iff.mp rfl⟩

def caughtSyntax (ts : Tokens) : Option Tokens := do
  let t ← simpleYield [.number 2] (← take [.word "try",.lc] ts)
  let t ← simpleYield [.word "e"] (← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] t)
  simpleYield [.number 3] (← take [.rc] t)

def cleanupSyntax (n : Nat) (ts : Tokens) : Option Tokens := do
  let t ← simpleYield [.number n] (← take [.rc,.word "finally",.lc] ts)
  simpleYield [.number (n+1)] (← take [.rc] t)

def Variant.syntaxBody (which : Variant) (ts : Tokens) : Option Tokens := do
  let t ← iteratorStart (← beginFn which.name [.word "instantiate"] ts)
  let t ← if which = .nested then take [.word "try",.lc] t else some t
  let t ← simpleYield [.number 1] t
  let t ← match which with
    | .handler => caughtSyntax t
    | .cleanup => do cleanupSyntax 3 (← simpleYield [.number 2] (← take [.word "try",.lc] t))
    | .nested => do cleanupSyntax 4 (← caughtSyntax t)
  let t ← take [.rc,.word "function",.word "Sentinel",.lp,.rp,.lc,.rc] t
  if which.extra then beginFn "Sentinel2" [] t >>= take [.rc] else some t

def sentinelName (extra : Bool) : Tokens → Option ((Nat × Nat) × Tokens)
  | ⟨.word "Sentinel",_⟩::t => some ((1,6),t)
  | ⟨.word "Sentinel2",_⟩::t => if extra then some ((3,7),t) else none
  | _ => none

def nextAction (extra : Bool) (ts : Tokens) : Option (Check × Tokens) := do
  if let some t := take [.word "assertIteratorNext",.lp,.word "iter",.comma] ts then
    let (x,t) ← scalar t
    return (⟨.next .undef,.result x false⟩,← endCall t)
  if let some t := doneCheck ts then return (finalNext,t)
  if let some t := stmt [.word "var",.word "exn",.eq,.word "new",.word "Sentinel"] ts then
    let t ← fnCall "assertIteratorResult" [.word "iter",.dot,.word "throw",.lp,.word "exn",.rp,
      .comma,.word "exn",.comma,.word "false"] t
    return (⟨.raise 5,.result (.object 5) false⟩,t)
  if let some t := take [.word "assertIteratorResult",.lp,.word "iter",.dot,.word "throw",.lp,
      .word "new"] ts then
    let ((_,id),t) ← sentinelName extra t
    let (v,t) ← scalar (← take [.rp,.comma] t)
    return (⟨.raise id,.result v false⟩,← stmt [.comma,.word "false",.rp] t)
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let ((target,_),t) ← sentinelName extra t
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "iter",.dot] t
  if let some t := take [.word "next",.lp,.rp] t then
    return (⟨.next .undef,.throws target⟩,← throwsEnd t)
  let ((_,id),t) ← sentinelName extra (← take [.word "throw",.lp,.word "new"] t)
  pure (⟨.raise id,.throws target⟩,← throwsEnd (← take [.rp] t))

def actions (extra : Bool) : Nat → Tokens → Option (History × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.rc] ts then return ([],t)
    let (check,t) ← nextAction extra ts
    let (rest,t) ← actions extra n t
    pure (check::rest,t)

def freshCalls : List Nat → History → Bool
  | _,[] => true
  | ids,⟨.raise id,_⟩::cs => !ids.contains id && freshCalls (id::ids) cs
  | ids,_::cs => freshCalls ids cs

def trials (extra : Bool) : List String → Tokens → Option (List History × Tokens)
  | [],ts => some ([],ts)
  | name::names,ts => do
    let (cs,t) ← actions extra 16 (← beginFn name [.word "iter"] ts)
    guard (!cs.isEmpty && freshCalls [] cs)
    let t ← fnCall name [.word "instantiate",.lp,.word "g",.rp] t
    let (rest,t) ← trials extra names t
    pure (cs::rest,t)

def instantiate (name : String) (delegate : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word name,.lp,.word "function"] ts
  let t ← if delegate then take [.star] t else some t
  let t ← afterWord "return" (← take [.lp,.word "g",.rp,.lc] t)
  let t ← if delegate then do take [.star] (← afterWord "yield" t) else some t
  stmt [.rc,.rp] (← fnCall "g" [] t)

def group (which : Variant) (ts : Tokens) : Option (List History × Tokens) := do
  let names := ["Test1","Test2","Test3","Test4","Test5","Test6"] ++
    (if which.extra then ["Test7"] else [])
  let (cases,t) ← trials which.extra names (← which.syntaxBody ts)
  let t ← instantiate which.name false (← take [.rc] t)
  pure (cases,← instantiate which.name true t)

end JsProof.Test262.SmIterationGc
