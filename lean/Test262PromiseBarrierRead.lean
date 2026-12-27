import Test262PromiseBarrierReadFunction

/-!
The reader consumes every statement. A captured callback refers to its actual declared slot. Reading a then parameter is allowed only within its own method. Item lists use the specified order and may repeat a thenable. Each occurrence receives fresh callbacks when the combinator requires them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier.Read
open PromiseMethod (take message block)

def slotName : String → Option Key
  | "p1OnFulfilled" => some (.first false)
  | "p1OnRejected" => some (.first true)
  | "p2OnFulfilled" => some (.second false)
  | "p2OnRejected" => some (.second true)
  | "p3OnFulfilled" => some (.third false)
  | "p3OnRejected" => some (.third true)
  | "pResolve" => some (.single false)
  | "pReject" | "pOnRejected" => some (.single true)
  | _ => none

def names : Nat → Env → Reader Env
  | 0,_,_ => none
  | n+1,e,⟨.word x,_⟩ :: t => do
    let key ← slotName x
    guard (!e.bindings.any (fun pair => pair.2 == key))
    let more := {e with bindings := (x,key) :: e.bindings}
    if let some rest := take [.semi] t then return (more,rest)
    names n more (← take [.comma] t)
  | _,_,_ => none

def bindings (s : Start) : Reader Env := fun ts => do
  if let some t := take [.word s.style] ts then
    if let some result := names 8 s.env t then return result
  return (s.env,ts)

def invoke (e : Env) (result : Bool) : Reader Command
  | ⟨.word x,_⟩ :: ⟨.lp,_⟩ :: ts => do
    let fn ← resolve e x
    if let .capability _ := fn then none
    let (v,t) ← if let some t := take [.rp] ts then pure (Atom.undef,t) else do
      let (v,t) ← literal ts
      pure (v,← take [.rp] t)
    let t ← if result then do
        message (← take [.comma,.word "undefined"] t)
      else take [.semi] t
    return (.call fn v result,t)
  | _ => none

def command (e : Env) : Reader Command := fun ts => do
  if let some (x,t) := check e ts then return (.observe x,t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    return ← invoke e true t
  if e.localPair.isSome then
    if e.dual then
      if let some t := take [.word "callCount1",.addEq,.number 1,.semi] ts then
        return (.increment false,t)
      if let some t := take [.word "callCount2",.addEq,.number 1,.semi] ts then
        return (.increment true,t)
    if let ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ⟨.word y,_⟩ :: ⟨.semi,_⟩ :: t := ts then
      let key ← binding x e.bindings
      let .current r ← resolve e y | none
      return (.save key r,t)
  invoke e false ts

def localNames : Reader (String × String)
  | ⟨.word x,_⟩ :: ⟨.comma,_⟩ :: ⟨.word y,_⟩ :: ts => do
    guard (x == "onFulfilled" || x == "onResolved" || x == "_" || x == "resolver")
    guard (y == "onRejected" || y == "rejector" || y == "rejecter")
    return ((x,y),ts)
  | _ => none

abbrev Items := List (String × List Command)

def item (style : String) (e : Env) : Reader (String × List Command) := fun ts => do
  let ⟨.word x,_⟩ :: t ← take [.word style] ts | none
  guard (x == "p1" || x == "p2" || x == "p3" || x == "a" || x == "p")
  let t ← take [.eq,.lc,.word "then"] t
  let t := (take [.colon,.word "function"] t).getD t
  let (pair,t) ← localNames (← take [.lp] t)
  let (body,t) ← block (command {e with localPair := some pair}) 17 (← take [.rp,.lc] t)
  return ((x,body),← take [.rc,.semi] t)

def items (style : String) (e : Env) : Nat → Items → Reader Items
  | 0,_,_ => none
  | n+1,old,ts => do
    if let some ((x,body),t) := item style e ts then
      guard (!old.any (fun pair => pair.1 == x))
      return ← items style e n ((x,body) :: old) t
    guard (!old.isEmpty)
    return (old,ts)

def startChecks (e : Env) : Nat → Reader (List Observation)
  | 0,_ => none
  | n+1,ts => do
    if let some (obs,t) := check e ts then
      let (rest,tail) ← startChecks e n t
      return (obs :: rest,tail)
    return ([],ts)

def bodyOf (x : String) : Items → Option (List Command)
  | [] => none
  | (name,body) :: more => if x == name then some body else bodyOf x more

def arguments (decls : Items) : Nat → Reader (List (List Command))
  | 0,_ => none
  | n+1,⟨.word x,_⟩ :: t => do
    let body ← bodyOf x decls
    if let some rest := take [.rb] t then return ([body],rest)
    let (more,rest) ← arguments decls n (← take [.comma] t)
    return (body :: more,rest)
  | _,_ => none

def method : String → Option Method
  | "all" => some .all
  | "allSettled" => some .settled
  | "any" => some .any
  | "race" => some .race
  | _ => none

def allowed : Method → Handler → Bool
  | _,.identity _ => true
  | .all,.inspect false _ _ | .settled,.inspect false _ _ | .any,.inspect true _ _ => true
  | .settled,.abrupt | .any,.sequence false | .race,.sequence _ => true
  | _,_ => false

def after (e : Env) : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (op,t) ← command e ts
    return op :: (← after e n t)

def program (ts : Tokens) : Option File := do
  let (s,t) ← client ts
  let (e,t) ← bindings s t
  let (decls,t) ← items s.style e 6 [] t
  let (before,t) ← startChecks e 17 t
  let ⟨.word k,_⟩ :: t ← take [.word "Promise",.dot] t | none
  let m ← method k
  guard (allowed m s.handler)
  let t ← take [.dot,.word "call",.lp,.word "Constructor",.comma,.lb] t
  let (xs,t) ← arguments decls 16 t
  let tail ← after e 33 (← take [.rp,.semi] t)
  return ⟨m,s.handler,before,xs,tail⟩

end JsProof.Test262.PromiseBarrier.Read
