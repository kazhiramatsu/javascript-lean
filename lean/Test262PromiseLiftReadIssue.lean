import Test262PromiseLiftReadCore

/-!
Each case either reads a fresh object or rewrites a pending promise's own data value before observing it. The non-callable values have no user callbacks. The four primitive tests install disjoint counters on the corresponding wrapper prototypes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift.Read
open PromiseMethod (take message)
open JsProof.Test262.Runtime (Lexeme)

def nullish : Reader Trial := fun ts => do
  let (e,t) ← throws ts
  let (m,t) ← call t
  guard (m == .cleanup || m == .recover)
  let (v,t) ← lit false t
  guard (v == undef || v == .primitive .null)
  return ({method := m,base := .primitive v,tests := [.raises e]},← throwsEnd t)

def attach (pre : List Check) (f : File) : Option File := do
  let p :: ps := f.trials | none
  guard (pre.isEmpty || p.method == .cleanup)
  return ⟨{p with tests := pre ++ p.tests} :: ps⟩

def nullishCases (ts : Tokens) : Option File := do
  let (pre,t) ← annotation ts
  attach pre (← group nullish t)

def notCallable : Reader Trial := fun ts => do
  let (e,t) ← throws ts
  let (.recover,t) ← call t | none
  let t ← take [.lc] t
  let (member,t) ← if let some rest := take [.word "then",.colon] t then do
      let (v,rest) ← lit true rest
      pure (Member.data v,rest)
    else pure (.inherited,t)
  return ({method := .recover,base := .plain,member,tests := [.raises e]},← throwsEnd (← take [.rc] t))

def reassigned : Reader Trial := fun ts => do
  let (v,t) ← lit true (← take [.word "p",.dot,.word "then",.eq] ts)
  let (e,t) ← throws (← take [.semi] t)
  let (.cleanup,t) ← call t | none
  let t ← take [.word "p",.comma,.word "thrower"] t
  return ({method := .cleanup,base := .pending,member := .data v,args := [.object original],tests := [.raises e]},← throwsEnd t)

def assignments (ts : Tokens) : Option File := do
  let (pre,t) ← annotation ts
  let t ← callback (← beginVar "thrower" (← helperSymbol t))
  let t ← pendingVar "p" (← take [.rc,.semi] (← poison t))
  attach pre (← group reassigned t)

def setupGetter (ts : Tokens) : Option (Target × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp] (← beginVar "poisonedThen" ts)
  let (base,t) ← if let some rest := take [.lc,.rc] t then pure (Target.plain,rest)
    else pure (Target.pending,← pending t)
  let t ← callback (← take [.comma,.str (chars "then"),.comma,.lc,.word "get",.colon] t)
  return (base,← take [.rc,.rc,.rp,.semi] (← poison t))

def setupThrow (ts : Tokens) : Option (Target × Tokens) := do
  if let some t := (do take [.lc,.word "then",.colon] (← beginVar "thrower" ts)) then
    let t ← callback t
    return (.plain,← take [.rc,.rc,.semi] (← poison t))
  let t ← pendingVar "thrower" ts
  let t ← callback (← take [.word "thrower",.dot,.word "then",.eq] t)
  return (.pending,← take [.rc,.semi] (← poison t))

def faultCall (base : Target) (name : String) (member : Member) : Reader Trial := fun ts => do
  let (e,t) ← throws ts
  let (m,t) ← if let some (m,tail) := call t then do
      pure (m,← take [.word name] tail)
    else do
      guard (base == .pending)
      let (m,t) ← method (← take [.word name,.dot] t)
      pure (m,← take [.lp] t)
  guard (m == .recover || m == .cleanup)
  return ({method := m,base,member,tests := [.raises e]},← throwsEnd t)

def fault (ts : Tokens) : Option File := do
  if let some (base,t) := setupGetter ts then
    return ← group (faultCall base "poisonedThen" .accessor) t
  let (base,t) ← setupThrow ts
  group (faultCall base "thrower" .throws) t

def primitive (name : String) : Reader Val := fun ts => do
  if name == "Symbol" then return (.symbol 1,← take [.word "Symbol",.lp,.rp] ts)
  let (v,t) ← lit false ts
  let valid : Bool := match v with
    | .primitive (.flag _) => name == "Boolean"
    | .primitive (.number _) => name == "Number"
    | .primitive (.text _) => name == "String"
    | _ => false
  guard valid
  return (v,t)

def coercible (name counter : String) : Reader Trial := fun ts => do
  let t ← setVar counter (.number 0) ts
  let t ← callback (← take [.word name,.dot,.word "prototype",.dot,.word "then",.eq] t)
  let t ← take [.word counter,.addEq,.number 1,.semi,.rc,.semi] t
  let (.recover,t) ← call t | none
  let (v,t) ← primitive name t
  let (n,t) ← calls counter (← take [.rp,.semi] t)
  return ({method := .recover,base := .primitive v,member := .counter,tests := [.called n]},t)

def wrappers (ts : Tokens) : Option File := do
  let (a,t) ← coercible "Boolean" "booleanCount" ts
  let (b,t) ← coercible "Number" "numberCount" t
  let (c,t) ← coercible "String" "stringCount" t
  let (d,[]) ← coercible "Symbol" "symbolCount" t | none
  return ⟨[a,b,c,d]⟩

end JsProof.Test262.PromiseLift.Read
