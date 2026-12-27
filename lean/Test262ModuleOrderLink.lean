import Test262ModuleOrderRead

/-!
The host supplies same-directory source texts. The shape check reads the
actual requests in source order and resolves identifiers to exported cells.
The late entry shares the early entry's already-running Module Record.
The call order of Promise.all's arguments affects its result array, but
both zero-argument signals fulfill with undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Objects
open ModuleTree (allowed)

def find : Graph → String → Option Source
  | [],_ => none
  | s :: tail,n => if s.name = n then some s else find tail n

structure Setup where
  entry : String
  code : Program
  provider : String
  keys : List String
  blocker : Modules.Binding
  parentReady : Modules.Binding
  leafReady : Modules.Binding
  first : Modules.Binding
  second : Modules.Binding
  deriving Repr

def signal (g : Graph) (provider path : String) : Option Modules.Binding := do
  let s ← find g path
  let .signal x := s.body | none
  guard (s.dependencies == [provider])
  s.locate (database g) x

def prepare (root : Source) (others : Graph) : Option Setup := do
  let .main p := root.body | none
  let g := root :: others
  guard (g.length == 6 && Modules.distinct (g.map Source.name))
  let [provider] := root.dependencies | none
  let init ← find g provider
  let .create keys := init.body | none
  guard init.requests.isEmpty
  let parent ← find g p.parent.request
  let leaf ← find g p.leaf.request
  let .empty := parent.body | none
  let .waitFor waitName := leaf.body | none
  let [left,dep] := parent.dependencies | none
  let [right,owner] := leaf.dependencies | none
  guard (dep == leaf.name && owner == provider)
  guard (Modules.distinct [root.name,provider,parent.name,leaf.name,left,right])
  let a ← signal g provider left
  let b ← signal g provider right
  let db := database g
  let blocker ← leaf.locate db waitName
  guard (a != b && a != blocker && b != blocker)
  guard (root.locate db p.trigger == some b && root.locate db p.blocked == some blocker)
  let first ← root.locate db p.first
  let second ← root.locate db p.second
  guard ((first == a && second == b) || (first == b && second == a))
  return ⟨root.name,p,provider,keys,blocker,a,b,first,second⟩

def link (root : Source) (others : Graph) : Option Setup := do
  let setup ← prepare root others
  let db := database (root :: others)
  guard (Modules.link db root.name == some .ready)
  guard (Modules.link db setup.code.leaf.request == some .ready)
  guard (Modules.link db setup.code.parent.request == some .ready)
  return setup

structure Linked (root : Source) (others : Graph) (p : Setup) : Prop where
  shape : prepare root others = some p
  initial : Modules.Links (database (root :: others)) root.name .ready
  early : Modules.Links (database (root :: others)) p.code.leaf.request .ready
  late : Modules.Links (database (root :: others)) p.code.parent.request .ready

theorem linked {root others p} (ok : link root others = some p) :
    Linked root others p := by
  unfold link at ok
  obtain ⟨setup,shape,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,r,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,b,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,a,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨shape,Modules.link_sound (eq_of_beq (allowed r)),
    Modules.link_sound (eq_of_beq (allowed b)),Modules.link_sound (eq_of_beq (allowed a))⟩

end JsProof.Test262.ModuleOrder
