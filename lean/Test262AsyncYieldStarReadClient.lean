import Test262AsyncYieldStarReadSource

/-!
Every nested handler must observe its reply, log size and at least one logged name. Successful inner completion is reported by paired then handlers. Each intermediate handler has a separate catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar.Read
open Destructuring.Read (take)
open AsyncDelegate (message arrow reportTail)

def argument (ts : Tokens) : Option (Request × Tokens) := do
  let (method,t) ← method (← take [.word "iter",.dot] ts)
  let t ← take [.lp] t
  if let some (arg,t) := text t then return (⟨method,some arg⟩,← take [.rp] t)
  return (⟨method,none⟩,← take [.rp] t)

def member (kind : Bool) (ts : Tokens) : Option (Member × Tokens) := do
  if let some t := take [.word "args",.lb] ts then
    let (i,t) ← number t
    return (.argument i kind,← take [.rb] t)
  guard (!kind)
  if let some t := take [.word "args",.dot,.word "length"] ts then return (.length,t)
  if let some t := take [.word "name"] ts then return (.name,t)
  if let some t := take [.word "value"] ts then return (.value,t)
  let t ← take [.word "thisValue"] ts
  if let some t := take [.dot,.word "name"] t then return (.receiverName,t)
  return (.receiver,t)

def query (ts : Tokens) : Option (Query × Tokens) := do
  if let some t := take [.word "v",.dot,.word "done"] ts then return (.done,t)
  if let some t := take [.word "v",.dot,.word "value"] ts then return (.value,t)
  if let some t := take [.word "log",.dot,.word "length"] ts then return (.length,t)
  let kind := take [.word "typeof"] ts
  let (i,t) ← number (← take [.word "log",.lb] (kind.getD ts))
  let (prop,t) ← member kind.isSome (← take [.rb,.dot] t)
  return (.observed i prop,t)

def expected : Reader Val
  | ⟨.word "obj",_⟩ :: t => some (.object 0,t)
  | ⟨.word "true",_⟩ :: t => some (.primitive (.flag true),t)
  | ⟨.word "false",_⟩ :: t => some (.primitive (.flag false),t)
  | ⟨.word "undefined",_⟩ :: t => some (.undef,t)
  | ⟨.number n,_⟩ :: t => some (.primitive (.number (.ofNat n)),t)
  | ⟨.str s,_⟩ :: t => some (.primitive (.text s),t)
  | _ => none

def claim (ts : Tokens) : Option (Claim × Tokens) := do
  let (q,t) ← query (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (value,t) ← expected (← take [.comma] t)
  return (⟨q,value⟩,← message t)

def claims : Nat → Reader (List Claim)
  | n+1,⟨.word "assert",line⟩ :: rest => do
    let (c,t) ← claim (⟨.word "assert",line⟩ :: rest)
    let (others,t) ← claims n t
    return (c :: others,t)
  | _,ts => some ([],ts)

def complete (xs : List Claim) : Bool :=
  xs.any (fun c => match c.query with | .value => true | _ => false) &&
    xs.any (fun c => match c.query with | .done => true | _ => false) &&
    xs.any (fun c => match c.query with | .length => true | _ => false) &&
    xs.any (fun c => match c.query with | .observed _ .name => true | _ => false)

def round (ts : Tokens) : Option (Round × Tokens) := do
  let (a,t) ← argument ts
  let t ← arrow (← take [.dot,.word "then",.lp,.word "v"] t)
  let (tests,t) ← claims 48 (← take [.lc] t)
  guard (complete tests)
  return (⟨a,tests⟩,t)

def rounds : Nat → Reader (List Round)
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← round ts
    if let some t := reportTail t then return ([a],t)
    let (later,t) ← rounds n t
    let t ← take [.rc,.rp,.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] t
    return (a :: later,t)

end JsProof.Test262.AsyncYieldStar.Read
