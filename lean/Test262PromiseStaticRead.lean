import Test262PromiseStaticSyntax

/-!
The grammar retains all expected values and the optional leading assertion. Closed bindings distinguish the two subclass bodies. A rejected constructor call has an explicit receiver and may create an empty array. The reader permits string diagnostics only after the tested arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
open PromiseTry (same readReceiver readKind family)
open AsyncPromiseTry (afterThrow)

abbrev Tokens := PromiseMethod.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
abbrev lexAll := PromiseMethod.lexAll

def method : Reader Method
  | ⟨.word "all",_⟩ :: ts => some (.group .all,ts)
  | ⟨.word "allSettled",_⟩ :: ts => some (.group .allSettled,ts)
  | ⟨.word "any",_⟩ :: ts => some (.group .any,ts)
  | ⟨.word "race",_⟩ :: ts => some (.group .race,ts)
  | ⟨.word "resolve",_⟩ :: ts => some (.resolve,ts)
  | ⟨.word "reject",_⟩ :: ts => some (.reject,ts)
  | ⟨.word "withResolvers",_⟩ :: ts => some (.withResolvers,ts)
  | _ => none

def annotation : Reader Header := fun ts => do
  let (op,ts) ← method (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word "Promise",.dot] ts)
  let ⟨.str kind,_⟩ :: ts ← take [.comma] ts | none
  return (⟨op,kind⟩,← message ts)

def readTrial (custom : Bool) : Reader Trial := fun ts => do
  let (expected,ts) ← readKind (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let (op,ts) ← method (← take [.comma,.word "function",.lp,.rp,.lc,.word "Promise",.dot] ts)
  let ts ← take [.dot,.word "call",.lp] ts
  let (receiver,ts) ←
    if custom then (take [.word "CustomPromise"] ts).map (fun tail => (PromiseTry.Attempt.throwing,tail))
    else readReceiver ts
  let arr := take [.comma,.lb,.rb] ts
  let tail ← take [.rp,.semi,.rc] (arr.getD ts)
  return (⟨op,⟨receiver,expected⟩,arr.isSome⟩,← message tail)

def readTrials : Nat → Reader (List Trial)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,ts => do
    let (one,tail) ← readTrial false ts
    let (more,rest) ← readTrials n tail
    return (one::more,rest)

def readCustom : Reader File := fun ts => do
  let decl := take [.word "function",.word "CustomPromise",.lp,.rp,.lc] ts
  let ts ← match decl with
    | some tail => some tail
    | none => take [.word "var",.word "CustomPromise",.eq,.word "function",.lp,.rp,.lc] ts
  let ts ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] (← afterThrow ts)
  let (trial,ts) ← readTrial true (← take (if decl.isSome then [] else [.semi]) ts)
  return (.prefixChecks none [trial],ts)

def readInspect (derived : Bool) (lhs : List Lexeme) : Reader PromiseTry.Inspect := fun ts => do
  let (ctor,ts) ← family derived (← same (lhs ++ [.dot,.word "constructor"]) ts)
  let ts ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ lhs ++ [.word "instanceof"]) (← message ts)
  let (target,ts) ← family derived ts
  let ⟨.word b,_⟩ :: rest ← take [.comma] ts | none
  guard (b == "true" || b == "false")
  return (⟨ctor,target,b == "true"⟩,← message rest)

def readCounted : Reader Check := fun ts => do
  let ts ← take [.word "var",.word "executor",.eq,.word "null",.semi,
    .word "var",.word "callCount",.eq,.number 0,.semi,
    .word "class",.word "SubPromise",.word "extends",.word "Promise",.lc,
    .word "constructor",.lp,.word "a",.rp,.lc,.word "super",.lp,.word "a",.rp,.semi,
    .word "executor",.eq,.word "a",.semi,.word "callCount",.addEq,.number 1,
    .semi,.rc,.rc,.word "var",.word "instance",.eq,.word "Promise",.dot] ts
  let (op,ts) ← method ts
  let ts ← take [.dot,.word "call",.lp,.word "SubPromise"] ts
  let ts ← match op with
    | .group _ => take [.comma,.lb,.rb] ts
    | .resolve | .reject => some ts
    | .withResolvers => none
  let (p,ts) ← readInspect true [.word "instance"] (← take [.rp,.semi] ts)
  let ⟨.number n,_⟩ :: ts ← same [.word "callCount"] ts | none
  guard (decide (n ≤ 2^53))
  let ⟨.str kind,_⟩ :: ts ← same [.word "typeof",.word "executor"] (← message ts) | none
  return (.counted op p ⟨n,kind⟩,← message ts)

def signature (field : String) : Reader Signature := fun ts => do
  let target : List Lexeme := [.word "instance",.dot,.word field]
  let ⟨.str kind,_⟩ :: ts ← same (.word "typeof" :: target) ts | none
  let ⟨.str name,_⟩ :: ts ← same (target ++ [.dot,.word "name"]) (← message ts) | none
  let ⟨.number arity,_⟩ :: ts ← same (target ++ [.dot,.word "length"]) (← message ts) | none
  guard (decide (arity ≤ 2^53))
  return (⟨kind,name,arity⟩,← message ts)

def readRecord (derived : Bool) : Reader Check := fun ts => do
  let ts ← take [.word "var",.word "instance",.eq,.word "Promise",.dot,.word "withResolvers"] ts
  let ts ← take (if derived then [.dot,.word "call",.lp,.word "SubPromise",.rp,.semi]
    else [.lp,.rp,.semi]) ts
  if let some (i,rest) := readInspect derived [.word "instance",.dot,.word "promise"] ts then
    return (.member derived i,rest)
  guard (!derived)
  let (r,ts) ← signature "resolve" ts
  let (j,ts) ← signature "reject" ts
  return (.fields r j,ts)

def readNative : Reader Check := fun ts => do
  let (.group op,ts) ← method (← take [.word "var",.word "p",.eq,.word "Promise",.dot] ts) | none
  let ts ← take [.lp,.lb,.rb,.rp,.semi,.word "assert",.lp] ts
  if let some rest := take [.bang,.bang,.lp,.word "p",.word "instanceof",.word "Promise",.rp] ts then
    return (.native op false,← message rest)
  let ts ← message (← take [.word "p",.word "instanceof",.word "Promise"] ts)
  let ts ← same [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "p",.rp] ts
  return (.native op true,← message (← take [.word "Promise",.dot,.word "prototype"] ts))

def readIdentity : Reader Check := fun ts => do
  let ⟨.number n,_⟩ :: ts ← take [.word "var",.word "p1",.eq,.word "Promise",.dot,
    .word "resolve",.lp] ts | none
  guard (decide (n ≤ 2^53))
  let ts ← take [.rp,.comma,.word "p2",.eq,.word "Promise",.dot,.word "resolve",.lp,
    .word "p1",.rp,.semi] ts
  return (.identity n,← message (← take [.word "p2"] (← same [.word "p1"] ts)))

def readPositive : Reader Check
  | ts@(⟨.word "var",_⟩ :: ⟨.word "executor",_⟩ :: _) => readCounted ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "p",_⟩ :: _) => readNative ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "p1",_⟩ :: _) => readIdentity ts
  | ts@(⟨.word "var",_⟩ :: ⟨.word "instance",_⟩ :: _) => readRecord false ts
  | ts => do
    readRecord true (← take [.word "class",.word "SubPromise",.word "extends",.word "Promise",.lc,.rc] ts)

def readFile : Reader File
  | ts@(⟨.word "assert",_⟩ :: _) => do
    let head := annotation ts
    let (trials,rest) ← readTrials 25 ((head.map Prod.snd).getD ts)
    return (.prefixChecks (head.map Prod.fst) trials,rest)
  | ts@(⟨.word "var",_⟩ :: ⟨.word "CustomPromise",_⟩ :: _) => readCustom ts
  | ts@(⟨.word "function",_⟩ :: _) => readCustom ts
  | ts => do
    let (c,tail) ← readPositive ts
    return (.positive c,tail)

def parse (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  return f

theorem parse_iff {ts : Tokens} {f : File} :
    parse ts = some f ↔ readFile ts = some (f,[]) := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil => cases ok; exact read
  · intro read
    rw [read]
    rfl

end JsProof.Test262.PromiseStatic
