import Test262PromiseCallableSyntax

/-!
The callback names, argument position, captured binding and selected method must agree. The identity method cannot contain a newline after return. Shared parsers handle contiguous >=, exact property-order checks, descriptor fields and the restricted arrow callback in assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open ProtoRealm.Read (take)
open ProxyCreate.Read (message)
open GeneratorMeta (ascii key)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := ProxyCreate.lexAll

def capability (save : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "NotPromise",.lp,.word "executor",.rp,.lc] ts
  let t ← if save then take [.word "executorFunction",.eq,.word "executor",.semi] t else some t
  take [.word "executor",.lp,.word "function",.lp,.rp,.lc,.rc,.comma,.word "function",
    .lp,.rp,.lc,.rc,.rp,.semi,.rc] t

def resolver (reject : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Promise",.lp,.word "function",.lp] ts
  let t ←
    if reject then
      match t with
      | ⟨.word x,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "reject",_⟩ :: tail =>
        if x == "resolve" || x == "_" then some tail else none
      | _ => none
    else do
      let t ← take [.word "resolve"] t
      pure ((take [.comma,.word "reject"] t).getD t)
  let destination := (Origin.resolving reject).binding
  take [.rp,.lc,.word destination,.eq,.word (if reject then "reject" else "resolve"),
    .semi,.rc,.rp,.semi] t

def element (reject : Bool) : Reader Group := fun ts => do
  let t ← take [.word "var",.word "thenable",.eq,.lc,.word "then"] ts
  let t := (take [.colon,.word "function"] t).getD t
  let t ← if reject then
      take [.lp,.word "_",.comma,.word "reject",.rp,.lc,.word "rejectElementFunction",
        .eq,.word "reject",.semi,.rc,.rc,.semi] t
    else
      take [.lp,.word "fulfill",.rp,.lc,.word "resolveElementFunction",.eq,.word "fulfill",
        .semi,.rc,.rc,.semi] t
  let t ← capability false t
  let t ← take [.word "NotPromise",.dot,.word "resolve",.eq,.word "function",.lp,
    .word "v",.rp,.lc,.word "return"] t
  ProxyOrigin.Read.sameLine t
  let ⟨.word name,_⟩ :: t ← take [.word "v",.semi,.rc,.semi,.word "Promise",.dot] t | none
  let kind ← match name,reject with
    | "all",false => some Group.all
    | "allSettled",b => some (Group.settled b)
    | "any",true => some Group.any
    | _,_ => none
  return (kind,← take [.dot,.word "call",.lp,.word "NotPromise",.comma,.lb,
    .word "thenable",.rb,.rp,.semi] t)

def origin : Reader Origin := fun ts => do
  let ⟨.word name,_⟩ :: ⟨.semi,_⟩ :: ts ← take [.word "var"] ts | none
  match name with
  | "executorFunction" =>
    let t ← capability true ts
    return (.executor,← take [.word "Promise",.dot,.word "resolve",.dot,.word "call",.lp,
      .word "NotPromise",.rp,.semi] t)
  | "resolveFunction" => return (.resolving false,← resolver false ts)
  | "rejectFunction" => return (.resolving true,← resolver true ts)
  | "resolveElementFunction" | "rejectElementFunction" =>
    let (g,t) ← element (name == "rejectElementFunction") ts
    return (.element g,t)
  | _ => none

def boolean : Reader Bool
  | ⟨.word "true",_⟩ :: ts => some (true,ts)
  | ⟨.word "false",_⟩ :: ts => some (false,ts)
  | _ => none

def nonConstructor (name : String) : Reader Test := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "prototype",.dot,.word "hasOwnProperty",.dot,.word "call",.lp,.word name,
    .comma,.str (ascii "prototype"),.rp,.comma] ts
  let (own,t) ← boolean t
  let t ← message t
  let (extra,t) ←
    if let some rest := take [.word "assert",.dot,.word "sameValue",.lp,.word "isConstructor",
        .lp,.word name,.rp,.comma] t then do
      let (flag,t) ← boolean rest
      pure (some flag,← message t)
    else pure (none,t)
  let t ← ProxyCreate.Read.callback (← take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma] t)
  let rest ← message (← take [.word "new",.word name,.lp,.rp,.semi,.rc] t)
  return (.nonConstructor own extra,rest)

def descriptor (name : String) : Reader Test := fun ts => do
  let (pre,ts) ←
    if let some tail := take [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot,
        .word "length",.comma] ts then do
      let ⟨.number n,_⟩ :: tail := tail | none
      pure (some n,← message tail)
    else pure (none,ts)
  let (.verify (.named obj) k request,rest) ←
    ProxyCreate.Read.verify (← take [.word "verifyProperty",.lp] ts) | none
  guard (name == obj)
  guard (k == key "length" || k == key "name")
  let .descriptor (some value) w e c := request | none
  return (.descriptor pre k value w e c,rest)

def observation (name : String) : Reader Test := fun ts => do
  if let some rest := take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,
      .word name,.rp] ts then return (.extensible,← message rest)
  if let some rest := take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
      .word "getPrototypeOf",.lp,.word name,.rp,.comma,.word "Function",.dot,.word "prototype"]
      ts then return (.parent,← message rest)
  if let some (.observe (.order (.named obj) names len label) .truth) :=
      ProxyCreate.Read.ordering ts then
    guard (name == obj && names == "propNames" && len == "lengthIndex" && label == "nameIndex")
    return (.ordered,[])
  if let some result := nonConstructor name ts then return result
  descriptor name ts

def readFile : Reader File := fun ts => do
  let (x,ts) ← origin ts
  let (test,tail) ← observation x.binding ts
  return (⟨x,test⟩,tail)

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

end JsProof.Test262.PromiseCallable
