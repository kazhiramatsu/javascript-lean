import Test262AsyncPromiseDispatchSetup
import Test262AsyncPromiseDispatchMethod

/-!
Full source clients of the four native combinators. The inspected
counter names are determined by actual declarations. The one direct
host listener without final assertions must have synchronous resolve
assertions. A trailing statement or an altered binding fails closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (take quoted number operation)

def comparator (name : String) : Reader Nat := fun ts => do
  let (n,ts) ← number (← take [.word name,.comma] (← assertSame ts))
  return (n,← endAssert ts)

def observeCounts (setup : Setup) : Reader (List Check) := fun ts => do
  match setup with
  | .numbered true _ =>
    let (a,ts) ← comparator "presolveCallCount" ts
    let (b,ts) ← comparator "cresolveCallCount" ts
    return ([.base a,.subclass b],ts)
  | .getter _ =>
    let (a,ts) ← comparator "getCount" ts
    let (b,ts) ← comparator "callCount" ts
    let (c,ts) ← lengthTest "errors" ts
    return ([.gets a,.calls b,.errors c],ts)
  | .resolveProbe .. => return ([],ts)
  | _ =>
    let (a,ts) ← comparator "callCount" ts
    return ([.calls a],ts)

def finalThen (ts : Tokens) : Option Unit := do
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
    .rp,.semi] ts | none
  return ()

def listener (operation : AsyncPromiseIter.Op) (setup : Setup) (target : Target)
    (ts : Tokens) : Option File := do
  let ts ← zeroArgs (← take [.rp,.dot,.word "then",.lp] ts)
  match setup with
  | .resolveProbe .. =>
    let [] ← take [.word "$DONE",.lp,.rp,.comma,.word "$DONE",.rp,.semi] ts | none
    return ⟨operation,setup,target,.inlineReport,[]⟩
  | .thenProbe .. =>
    let (checks,ts) ← observeCounts setup (← take [.lc] ts)
    let [] ← take [.word "$DONE",.lp,.rp,.semi,.rc,.comma,.word "$DONE",.rp,.semi] ts | none
    return ⟨operation,setup,target,.inlineReport,checks⟩
  | .getter _ =>
    let (msg,ts) ← quoted (← take [.lc,.word "$DONE",.lp] ts)
    guard (!msg.isEmpty)
    let ts ← take [.rp,.semi,.rc,.comma,.lp,.lc,.word "errors",.rc,.rp] ts
    let (checks,ts) ← observeCounts setup (← take [.lc] (← arrow ts))
    finalThen ts
    return ⟨operation,setup,target,.aggregate,checks⟩
  | _ =>
    let (checks,ts) ← observeCounts setup (← take [.lc] ts)
    finalThen ts
    return ⟨operation,setup,target,.fulfilled,checks⟩

def selected : Reader Target := fun ts => do
  if let some rest := take [.lp] ts then return (.direct,rest)
  let ts ← take [.dot,.word "call",.lp] ts
  if let some rest := take [.word "Custom",.comma] ts then return (.explicit .custom,rest)
  return (.explicit .native,← take [.word "Promise",.comma] ts)

def numberedClient (ts : Tokens) : Option File := do
  let (setup,ts) ← numbered ts
  let (op,ts) ← operation (← take [.word "Promise",.dot] ts)
  let (target,ts) ← selected ts
  guard (canSelect setup target.owner)
  listener op setup target (← take [.word "values"] ts)

def nativeAny (ts : Tokens) :=
  take [.word "Promise",.dot,.word "any",.lp] ts

def parse (ts : Tokens) : Option File := do
  if let some f := numberedClient ts then return f
  if let some (setup,tail) := getter ts then
    let tail ← nativeAny tail
    let tail ← if setup.values.isEmpty then take [.lb,.rb] tail else take [.word "promises"] tail
    return ← listener .any setup .direct tail
  if let some (setup,tail) := eachPromise ts then
    return ← listener .any setup .direct (← take [.word "promises"] (← nativeAny tail))
  if let some (setup,tail) := thenProbe ts then
    return ← listener .any setup .direct (← take [.lb,.word "promise",.rb] (← nativeAny tail))
  let (arity,tail) ← resolveProbe ts
  let (n,tail) ← number (← take [.lb] (← nativeAny tail))
  listener .any (.resolveProbe n arity) .direct (← take [.rb] tail)

theorem parse_unique {ts : Tokens} {a b : File}
    (h : parse ts = some a) (k : parse ts = some b) : a = b :=
  Option.some.inj (h.symm.trans k)

end JsProof.Test262.AsyncPromiseDispatch
