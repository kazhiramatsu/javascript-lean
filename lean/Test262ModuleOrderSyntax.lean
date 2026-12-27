import Test262ModuleSettlement
import Test262ModuleTreeRead

/-!
Two dynamic imports sharing a suspended Module. Static imports precede
the body. All three resolver records are allocated in one ordinary Module.
Labels and the assertion's expected array are independent source values.
The Module goal prohibits Script-only declarations and HTML comments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Runtime.Parse.Reader α

structure Branch where
  request : String
  label : Text
  deriving Repr

structure Program where
  logs : String
  imports : String
  trigger : String
  parent : Branch
  leaf : Branch
  first : String
  second : String
  blocked : String
  rejects : Bool
  expected : List Text
  deriving Repr

inductive Role where
  | main (p : Program)
  | create (names : List String)
  | signal (name : String)
  | waitFor (name : String)
  | empty
  deriving Repr

structure Source where
  name : String
  requests : ModuleLive.Code
  body : Role
  deriving Repr

abbrev Graph := List Source

def Role.items : Role → List Modules.Item
  | .main p => [.declaration p.logs .unsupported,.declaration p.imports .unsupported]
  | .create keys => keys.flatMap fun x => [.declaration x .unsupported,.publish x x]
  | .signal _ | .waitFor _ => [.effect .unsupported]
  | .empty => []

def Source.info (s : Source) :=
  Modules.record (s.requests.map (ModuleLive.project s.requests) ++ s.body.items)

def Source.dependencies (s : Source) := (Modules.requests s.info).eraseDups

def database (sources : Graph) : Modules.Table :=
  sources.map fun u => (u.name,.valid u.info)

def Source.locate (s : Source) (db : Modules.Table) (x : String) : Option Modules.Binding := do
  let (r,key) ← ModuleLive.sourceOf x s.requests
  let .found ref ← ModuleLive.resolve db r.name key | none
  return ref

namespace Read
open ModuleAsync.Read (take name)

def arrow (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩ :: t ← take [.lp,.rp] ts | none
  return t

def branch (logs : String) (ts : Tokens) : Option (Branch × Tokens) := do
  let ⟨.str spec,_⟩ :: t ← take [.word "import",.lp] ts | none
  let request ← Modules.Parse.ascii spec
  guard (Modules.fileFormat request == some .javascript)
  let t ← arrow (← take [.rp,.dot,.word "finally",.lp] t)
  let ⟨.str label,_⟩ :: t ← take [.word logs,.dot,.word "push",.lp] t | none
  return (⟨request,label⟩,← take [.rp,.rp] t)

def thenArrow (ts : Tokens) := do arrow (← take [.dot,.word "then",.lp] ts)

def discard (ts : Tokens) : Option Tokens := do
  let t ← arrow (← take [.dot,.word "catch",.lp] ts)
  take [.lc,.rc,.rp] t

def allStart (ts : Tokens) := take [.word "Promise",.dot,.word "all",.lp,.lb] ts

def promise (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name ts
  return (x,← take [.dot,.word "promise"] t)

def release (ts : Tokens) : Option (String × String × String × Bool × Tokens) := do
  let (a,t) ← promise (← allStart ts)
  let (b,t) ← promise (← take [.comma] t)
  let (x,t) ← name (← take [.rb,.rp,.dot,.word "then",.lp] t)
  let ⟨.dot,_⟩ :: ⟨.word fn,_⟩ :: t := t | none
  guard (fn == "resolve" || fn == "reject")
  return (a,b,x,fn == "reject",← take [.rp,.semi] t)

def comparison (logs imports : String) (ts : Tokens) : Option (List Text) := do
  let t ← thenArrow (← take [.word imports] ts)
  let t ← take [.lc,.word "assert",.dot,.word "compareArray",.lp,.word logs,.comma,.lb] t
  let ⟨.str a,_⟩ :: ⟨.comma,_⟩ :: ⟨.str b,_⟩ :: t := t | none
  let [] ← take [.rb,.rp,.semi,.word "$DONE",.lp,.rp,.semi,.rc,.rp,.semi] t | none
  return [a,b]

def main (ts : Tokens) : Option Program := do
  let (logs,t) ← name (← take [.word "let"] ts)
  let (imports,t) ← name (← take [.eq,.lb,.rb,.semi,.word "const"] t)
  let (trigger,t) ← promise (← allStart (← take [.eq] t))
  let (parent,t) ← branch logs (← thenArrow t)
  let t ← discard (← take [.rp] t)
  let (leaf,t) ← branch logs (← take [.comma] t)
  let t ← discard t
  let t := match t with | ⟨.comma,_⟩ :: more => more | _ => t
  let (a,b,x,reject,t) ← release (← take [.rb,.rp,.semi] t)
  let expected ← comparison logs imports t
  return ⟨logs,imports,trigger,parent,leaf,a,b,x,reject,expected⟩

end Read

end JsProof.Test262.ModuleOrder
