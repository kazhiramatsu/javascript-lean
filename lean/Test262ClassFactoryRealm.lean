import Test262ClassFactoryHandle

/-!
Every factory invocation evaluates its closed class body again.
Allocation of the class precedes any optional instance and host-handle
allocations. The resulting owner identifies the private environment and
records its realm. Freshness holds even for a shared indirect eval.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

def result (s : Fresh.World) (info : Fresh.ClassInfo) (instanceResult : Bool) :
    Option (ObjectId × Fresh.World) :=
  if instanceResult then Fresh.create s info else some (info.cls.ctor,s)

def ResultOf (s : Fresh.World) (info : Fresh.ClassInfo) (instanceResult : Bool)
    (id : ObjectId) (next : Fresh.World) : Prop :=
  if instanceResult then Fresh.Created s info id next else id = info.cls.ctor ∧ next = s

theorem result_of {s info instanceResult id next}
    (ok : result s info instanceResult = some (id,next)) :
    ResultOf s info instanceResult id next := by
  cases instanceResult
  · cases ok; exact ⟨rfl,rfl⟩
  · exact Fresh.created ok

def expose (s : Fresh.World) (handles : Domains) (id : ObjectId) (domain : Domain)
    (origin : Origin) : Option (Fresh.World × Domains) :=
  if origin = .foreignFunction then attach s handles id domain else some (s,handles)

def Exposed (s : Fresh.World) (handles : Domains) (id : ObjectId) (domain : Domain)
    (origin : Origin) (next : Fresh.World) (out : Domains) : Prop :=
  if origin = .foreignFunction then Attached s handles id domain next out
  else next = s ∧ out = handles

theorem exposed {s handles id domain origin next out}
    (ok : expose s handles id domain origin = some (next,out)) :
    Exposed s handles id domain origin next out := by
  rw [expose] at ok
  rw [Exposed]
  split
  · rename_i yes
    rw [ite_eq_left yes] at ok
    exact attached ok
  · rename_i no
    rw [ite_eq_right no] at ok
    cases ok
    exact ⟨rfl,rfl⟩

def produce (w : World) (f : Builder) (u : Use) : Option (ObjectId × World) := do
  let (info,s) ← Fresh.evaluate w.state none [] none ⟨f.items,none⟩
  let (id,built) ← result s info f.instanceResult
  let (next,handles) ← expose built w.handles id u.domain f.origin
  if info.cls.ctor < next.heap.nodes.length then
    return (info.cls.ctor,⟨next.bind u.name (.object id),
      (info.cls.ctor,u.domain)::w.origins,handles⟩)
  else none

def Produced (w : World) (f : Builder) (u : Use) (owner : ObjectId) (out : World) : Prop :=
  owner = w.state.heap.nodes.length ∧ owner < out.state.heap.nodes.length ∧
  out.origins = (owner,u.domain)::w.origins ∧
  ∃ info s id built next, Fresh.build w.state none [] none ⟨f.items,none⟩ = some (info,s) ∧
    info.cls.ctor = owner ∧ info.env = [⟨owner,Fresh.names f.items⟩] ∧
    ResultOf s info f.instanceResult id built ∧
    Exposed built w.handles id u.domain f.origin next out.handles ∧
    out.state = next.bind u.name (.object id)

theorem produced {w f u owner out}
    (ok : produce w f u = some (owner,out)) : Produced w f u owner out := by
  rw [produce] at ok
  obtain ⟨⟨info,s⟩,made,ok⟩ := splitBind ok
  obtain ⟨⟨id,built⟩,ran,ok⟩ := splitBind ok
  obtain ⟨⟨next,handles⟩,saved,ok⟩ := splitBind ok
  change (if info.cls.ctor < next.heap.nodes.length then
    some (info.cls.ctor,World.mk (next.bind u.name (.object id))
      ((info.cls.ctor,u.domain)::w.origins) handles) else none) = some (owner,out) at ok
  split at ok
  · rename_i live
    cases ok
    have start := (Fresh.evaluated made).1
    have props := Fresh.lexical start
    exact ⟨props.1,live,rfl,info,s,id,built,next,start,rfl,props.2.2.1,
      result_of ran,exposed saved,rfl⟩
  · cases ok

def Program.prepare (p : Program) : Option World := do
  let (_,middle) ← produce {} p.factory p.first
  let (_,after) ← produce middle p.factory p.second
  return after

def Program.Ready (p : Program) (after : World) : Prop :=
  ∃ one middle two, Produced {} p.factory p.first one middle ∧
    Produced middle p.factory p.second two after ∧ one < two ∧
    lookup one after.origins = some p.first.domain ∧
    lookup two after.origins = some p.second.domain

theorem Program.prepared {p : Program} {after}
    (ok : p.prepare = some after) : p.Ready after := by
  rw [prepare] at ok
  obtain ⟨⟨one,middle⟩,a,ok⟩ := splitBind ok
  obtain ⟨⟨two,next⟩,b,ok⟩ := splitBind ok
  cases ok
  have first := produced a
  have second := produced b
  have lt : one < two := second.1.symm ▸ first.2.1
  refine ⟨one,middle,two,first,second,lt,?_,?_⟩
  · rw [second.2.2.1,first.2.2.1,lookup,ite_eq_right (Nat.ne_of_lt lt),lookup,ite_eq_left rfl]
  · rw [second.2.2.1,lookup,ite_eq_left rfl]
end JsProof.Test262.Classes.Factory
