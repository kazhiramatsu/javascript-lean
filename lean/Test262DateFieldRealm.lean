import Test262DateInstance

/-!
A projected Date realm with Object.prototype.valueOf, ordinary object
literals and their own toString callbacks. Each binding allocates a
fresh literal and a fresh function. No getter or proxy is present.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldRealm
open Objects Objects.Dates
open GeneratorMeta (key)
open IntrinsicOwn (Reads)

def realm : DateRealm.Realm := {DateRealm.Example.realm with
  calls := fun i => DateRealm.Example.realm.calls i || i == 9 || i == 10}

def data (i : ObjectId) := Descriptor.data (.object i) true false true
def root : Object := {properties := [(key "valueOf",data 9)]}
def ctor : Object := {prototype := some 3, properties := [
  (key "prototype",.data (.object 1) false false false),(key "UTC",data 10)]}
def fn : Object := {prototype := some 3}

def initial (s : S) : World S :=
  ⟨⟨[ctor,DateRealm.Example.box "getTime" 2,fn,DateRealm.Example.box "call" 4,{},
    DateRealm.Example.box "constructor" 6,{},root,{},fn,fn],s⟩,fun _ => none⟩

structure Ready (w : World S) : Prop where
  active : DateRealm.Live realm .getTime w
  object : w.heap.node 7 = some root
  staticFn : TemporalBuiltin.ValueSlot w.heap 0 "UTC" 10
  inherited : w.heap.node 9 = some fn

theorem ready (s : S) : Ready (initial s) :=
  ⟨⟨⟨ctor,rfl,rfl⟩,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    ⟨fn,rfl,rfl,rfl⟩,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    rfl,⟨ctor,rfl,rfl⟩,rfl⟩

variable {w t : World S} {i f : ObjectId}

theorem Ready.keep (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.active.preserved ext,(ext.2 _ _ pre.object).1,DateRealm.keeps ext pre.staticFn,
    (ext.2 _ _ pre.inherited).1⟩

def Called (w : World S) : Bool → Prop
  | false => realm.calls 10 = true ∧ Reads w.heap 0 (key "UTC") (.object 10)
  | true => realm.calls 0 = true

theorem Ready.call (pre : Ready w) (ctor : Bool) : Called w ctor := by
  cases ctor with
  | false => exact ⟨rfl,pre.staticFn.read⟩
  | true => rfl

def literal (f : ObjectId) : Object :=
  {prototype := some 7,properties := [(key "toString",.fresh (.object f))]}

def add (w : World S) :=
  (w.push (literal (w.heap.nodes.length + 1)) none).push fn none

structure Handle (w : World S) (i f : ObjectId) : Prop where
  node : w.heap.node i = some (literal f)
  closure : w.heap.node f = some fn
  fresh : f ≠ 9
  notDate : w.internal i = none

theorem Handle.keep (arg : Handle w i f) (ext : w.extendsHeap t) : Handle t i f :=
  ⟨(ext.2 _ _ arg.node).1,(ext.2 _ _ arg.closure).1,arg.fresh,
    (ext.2 _ _ arg.node).2.trans arg.notDate⟩

theorem added (pre : Ready w) : w.extendsHeap (add w) ∧
    Handle (add w) w.heap.nodes.length (w.heap.nodes.length+1) := by
  let n := w.heap.nodes.length
  let a := w.push (literal (n+1)) none
  obtain ⟨_,node,slot,first⟩ := World.pushed w (literal (n+1)) none
  obtain ⟨_,closure,_,second⟩ := World.pushed a fn none
  have next : a.heap.nodes.length = n+1 := by
    change (w.heap.nodes ++ [_]).length = _
    rw [List.length_append];rfl
  rw [next] at closure
  have old := second.2 _ _ node
  exact ⟨World.append first second,old.1,closure,
    Nat.ne_of_gt (Nat.lt_succ_of_lt (Heap.node_lt pre.inherited)),old.2.trans slot⟩

end JsProof.Test262.DateFieldRealm
