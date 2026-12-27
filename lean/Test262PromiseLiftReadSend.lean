import Test262PromiseLiftReadCore
import Test262PromiseLiftInvoke

/-!
The forwarded values are source operands. Primitive comparisons exclude object literals because separately evaluated object expressions have different identities. The full wrapper suite parses the metadata and construction checks for both arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift.Read
open PromiseMethod (take message sameLine)

def fresh (name : String) (ts : Tokens) :=
  do take [.lc,.rc,.semi] (← beginVar name ts)

def arrow (ts : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp] ts
  guard (sameLine t)
  take [.arrow,.lc] t

def present (ts : Tokens) : Option File := do
  let t ← fresh "thenResult" ts
  let t ← callback (← beginVar "Thenable" t)
  let t ← callback (← take [.rc,.semi,.word "Thenable",.dot,.word "prototype",.dot,.word "then",.eq] t)
  let t ← take [.word "thenResult",.semi,.rc,.semi] (← returning t)
  let (.cleanup,t) ← call (← same t) | none
  let t ← take [.word "new",.word "Thenable",.lp,.rp,.rp,.comma,.word "thenResult"] t
  one {method := .cleanup,base := .inherited,member := .capture,tests := [.returned]} (← message t)

def proxy (ts : Tokens) : Option File := do
  let t ← setVar "called" (.word "false") ts
  let t ← take [.word "new",.word "Proxy",.lp,.word "Promise",.dot,.word "resolve",.lp,.rp,
    .comma,.lc,.rc,.rp,.semi] (← beginVar "p" t)
  let (.chain,t) ← access (← beginVar "oldThen" t) | none
  let (.chain,t) ← access (← take [.semi] t) | none
  let t ← arrow (← take [.eq] t)
  let (.cleanup,t) ← call (← take [.word "called",.eq,.word "true",.semi,.rc,.semi] t) | none
  let t ← take [.word "p",.rp,.semi] t
  let (yes,t) ← flag (← compare "called" t)
  let (.chain,t) ← access (← message t) | none
  one {method := .cleanup,base := .proxy,member := .counter,tests := [.marked yes]}
    (← take [.eq,.word "oldThen",.semi] t)

def wrapperChecks (name : String) (reject : Bool) : Reader (List Check) := fun ts => do
  let (expected,t) ← string (← take [.word "typeof",.word name,.comma] (← same ts))
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word name,.comma,
    .word "originalFinallyHandler"] (← message t)
  let (n,t) ← numeral (← take [.word name,.dot,.word "length",.comma] (← same (← message t)))
  let (display,t) ← string (← take [.word name,.dot,.word "name",.comma] (← same (← message t)))
  let (helper,t) ← flag (← take [.word "isConstructor",.lp,.word name,.rp,.comma] (← same (← message t)))
  let (err,t) ← kind (← take [.word "assert",.dot,.word "throws",.lp] (← message t))
  let t ← take [.word "new",.word name,.lp,.rp,.semi,.rc] (← arrow (← take [.comma] t))
  return ([.wrapperType reject expected,.distinct reject,.length reject n,.display reject display,
    .isConstructor reject helper,.construct reject err],← message t)

def declarations (x y : String) (ts : Tokens) : Option Tokens := do
  let t ← setVar x (.word "null") ts
  setVar y (.word "null") t

def capture (x y : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "target",.dot,.word "then",.eq,.word "function",.lp,.word "a",.comma,
    .word "b",.rp,.lc,.word "callCount",.addEq,.number 1,.semi] ts
  let t ← take [.word "thisValue",.eq,.word "this",.semi,.word "argCount",.eq,
    .word "arguments",.dot,.word "length",.semi] t
  let t ← take [.word x,.eq,.word "a",.semi,.word y,.eq,.word "b",.semi] t
  take [.word "returnValue",.semi,.rc,.semi] (← returning t)

def parameter : Reader Val := fun ts => do
  let (.primitive v,t) ← lit false ts | none
  return (.primitive v,t)

def comparedArgs : Reader (List Check) := fun ts => do
  let (a,t) ← parameter (← compare "firstArg" ts)
  let (b,t) ← parameter (← compare "secondArg" (← message t))
  return ([.argument false a,.argument true b],← message t)

def send (ts : Tokens) : Option File := do
  let (base,t) ← if let some rest := fresh "target" ts then pure (Target.plain,rest)
    else pure (Target.pending,← pendingVar "target" ts)
  let t ← setVar "callCount" (.number 0) (← fresh "returnValue" t)
  let t ← declarations "thisValue" "argCount" t
  let (fn,t) ← if let some rest := declarations "resolve" "reject" t then do
      let t ← capture "resolve" "reject" rest
      let t ← callback (← beginVar "originalFinallyHandler" t)
      pure (true,← beginVar "result" (← take [.rc,.semi] t))
    else do
      let t ← setVar "result" (.word "null") (← declarations "firstArg" "secondArg" t)
      pure (false,← take [.word "result",.eq] (← capture "firstArg" "secondArg" t))
  let (m,t) ← call t
  guard (m == .cleanup || (!fn && m == .recover))
  let t ← take [.word "target",.comma] t
  let (v,t) ← if fn then do
      pure (Objects.Value.object original,← take [.word "originalFinallyHandler"] t)
    else parameter t
  let (a,t) ← parameter (← take [.comma] t)
  let (b,t) ← parameter (← take [.comma] t)
  let (count,t) ← calls "callCount" (← take [.rp,.semi] t)
  let (arity,t) ← calls "argCount" (← equal "thisValue" "target" t)
  let (args,t) ← if fn then do
      let (x,t) ← wrapperChecks "resolve" false t
      let (y,t) ← wrapperChecks "reject" true t
      pure (x ++ y,t)
    else comparedArgs t
  let tests := [.called count,.receiver,.count arity] ++ args ++ [.returned]
  one {method := m,base,member := .capture,args := [v,a,b],tests}
    (← equal "result" "returnValue" t)

end JsProof.Test262.PromiseLift.Read
