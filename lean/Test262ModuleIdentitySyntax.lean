import Test262ModuleIdentityPool
import Test262ModuleSourceBindingRead
import Test262ModuleDeferredEdges

/-!
The importing module binds an ordinary namespace, two static deferred
namespaces, a re-export and a dynamic deferred result. Consume each
assertion including its operator. The graph inputs supply both bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleIdentity
open Modules (File Request)

structure Import where
  request : Request
  name : String
  deriving Repr

structure Bridge where
  owner : String
  binding : String
  deriving Repr

structure Entry where
  eager : Import
  first : Import
  second : Import
  via : Import
  external : String
  dynamic : Import
  comparisons : List Bool
  deriving Repr

structure Program where
  name : String
  entry : Entry
  middle : String
  bridge : Bridge
  leaf : ModuleLive.UnitSource
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleLive.Parse (binding assertion allowed)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleDeferredGraph.Read (edges)

def header : Reader (Request × Modules.ImportKind) := fun ts => do
  let ([.request req kind],t) ← Modules.Parse.imports (← take [.word "import"] ts) | none
  guard (req.format == .javascript)
  return ((req,kind),t)

def space (deferred : Bool) : Reader Import := fun ts => do
  let ((req,.namespaceObject k),t) ← header ts | none
  guard (req.deferred == deferred && allowed k)
  return (⟨req,k⟩,t)

def dynamic : Reader Import := fun ts => do
  let (x,t) ← binding (← take [.word "const"] ts)
  let ⟨.str text,_⟩ :: t ← take [.eq,.word "await",.word "import",.dot,.word "defer",.lp] t | none
  let name ← Modules.Parse.ascii text
  guard (Modules.fileFormat name == some .javascript)
  return (⟨{name,deferred := true},x⟩,← take [.rp,.semi] t)

def compare (a b : Import) : Reader Bool := fun ts => do
  let (.observe equal (.name x) (.name y),t) ← assertion (← take [.word "assert"] ts) | none
  guard (x == a.name && y == b.name)
  return (equal,t)

def entry (ts : Tokens) : Option Entry := do
  let (ordinary,t) ← space false ts
  let (a,t) ← space true t
  let (b,t) ← space true t
  let ((req,.named key name),t) ← header t | none
  guard (!req.deferred && allowed name)
  let c : Import := ⟨req,name⟩
  let (d,t) ← dynamic t
  let (ab,t) ← compare a b t
  let (ac,t) ← compare a c t
  let (ad,t) ← compare a d t
  let (ae,[]) ← compare a ordinary t | none
  return ⟨ordinary,a,b,c,key,d,[ab,ac,ad,ae]⟩

def forward (ts : Tokens) : Option Bridge := do
  let ([.deferred target x],t) ← edges (ts.length+1) ts | none
  let [] ← take [.word "export",.lc,.word x,.rc,.semi] t | none
  return ⟨target,x⟩

def decode : List File → Option Program
  | [r,f,d] => do
    return ⟨r.name,← parse entry r,f.name,← parse forward f,← ModuleLive.Parse.one d⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | graph : Parsed entry r e → Parsed forward f b → ModuleLive.Parse.one d = some u →
      Reads [r,f,d] ⟨r.name,e,f.name,b,u⟩

theorem decoded {files p} (ok : decode files = some p) : Reads files p := by
  unfold decode at ok
  split at ok
  · obtain ⟨_,root,h⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨_,bridge,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,leaf,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed root) (parsed bridge) leaf
  · contradiction

end Read
end JsProof.Test262.ModuleIdentity
