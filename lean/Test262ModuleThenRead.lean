import Test262ModuleThenImport

/-!
Read the actual parameter at each use. The receiver of a global
callback, mutable outer binding and optional generator counter are
distinct from that parameter. Generator advancement and construction
are separate operations from an ordinary call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

namespace Read

open ModuleAsync.Read (take name sameLine)
open ModuleLive.Parse (literal)

def access : Reader Access
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.dot,_⟩ :: ts => do
    return (.call .generatorNext,← take [.word "next",.lp,.rp,.dot,.word "value"] ts)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.call .apply,ts)
  | ⟨.dot,_⟩ :: ⟨.word "name",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts =>
    some (.call .staticName,ts)
  | ⟨.dot,_⟩ :: ⟨.word "name",_⟩ :: ts => some (.name,ts)
  | ts => some (.read,ts)

def inspect (x : String) (ts : Tokens) : Option (String × Access × Tokens) := do
  let (construct,t) := match ts with
    | ⟨.word "new",_⟩ :: rest => (true,rest)
    | _ => (false,ts)
  let ⟨.word key,_⟩ :: t ← take [.word x,.dot] t | none
  if construct then
    return (key,.call .constructValue,← take [.lp,.rp,.dot,.word "valueOf",.lp,.rp] t)
  let (op,t) ← access t
  return (key,op,t)

def expect (ts : Tokens) : Option (Datum × Tokens) := do
  let (v,ts) ← literal (← take [.comma] ts)
  let t := match ts with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: t => t
    | _ => ts
  return (v,← take [.rp,.semi] t)

def action (x : String) (write counter : Option String) : Reader Action
  | ⟨.word "assert",_⟩ :: ts => do
    let (key,op,t) ← inspect x (← take [.dot,.word "sameValue",.lp] ts)
    let (v,t) ← expect t
    return (.observe key op v,t)
  | ⟨.word "fnGlobalObject",_⟩ :: ts => do
    let ⟨.word key,_⟩ :: t ← take [.lp,.rp,.dot] ts | none
    guard (ModuleGlobal.fresh key)
    return (.invoke key,← take [.lp,.rp,.semi] t)
  | ⟨.word y,_⟩ :: ⟨.increment,false⟩ :: ⟨.semi,_⟩ :: t => do
    guard (counter == some y && x != y)
    return (.count,t)
  | ⟨.word y,_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard (write == some y && x != y)
    let (v,t) ← literal ts
    return (.write y v,← take [.semi] t)
  | _ => none

def actions (x : String) (write counter : Option String) : Nat → Reader (List Action)
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: ts => some ([],ts)
  | n+1,ts => do
    let (item,t) ← action x write counter ts
    let (more,t) ← actions x write counter n t
    return (item :: more,t)

def body (x : String) (write counter : Option String) (ts : Tokens) :
    Option (List Action × Tokens) := do
  let (items,t) ← actions x write counter (ts.length+1) ts
  guard (items.any Action.comparison)
  guard ((items.filter (fun a => a == .count)).length == (if counter.isSome then 1 else 0))
  return (items,t)

def handler (iterator : Bool) (counter : Option String) (ts : Tokens) :
    Option (List Action × Tokens) := do
  let (x,t) ← arrow iterator ts
  let (items,t) ← body x none counter t
  return (items,← take [.rp] t)

def inner (pre : Prefix) (frame : Frame) (ts : Tokens) : Option (Program × Tokens) := do
  let (request,t) ← chain pre ts
  let (items,t) ← handler false none t
  return (⟨request,frame,items⟩,t)

def direct (pre : Prefix) (scope : Surround) (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← inner pre (.direct scope) ts
  return (p,← report t)

end Read

end JsProof.Test262.ModuleThen
