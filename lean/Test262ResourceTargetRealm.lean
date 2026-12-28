import Test262ResourceNewTargetRead

/-! A local intrinsic pair and a disjoint foreign pair. The realm
of a dynamically created, empty Function is recorded when it is
allocated. The replacement prototype is read later, after assignment.
The extra realm is exposed only through the host-enabled grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

abbrev Slots := Resources.Slots ResourcePromise.Data

def start (k : Family) : World :=
  let h := ResourceBuiltin.realm k
  let gl := (((ResourceBuiltin.extraGlobal k).put (key "Reflect") (native 28)).put
    (key "Array") (native 30)).put (key "Test262Error") (native 34)
  let proto := (plain.put (key "call") (native 23)).put (key "bind") (native 33)
  let t := ((h.setNode 1 proto).setNode 2 gl).setNode 15
    ((objectCtor.put (key "getOwnPropertyDescriptor") (native 27)).put (key "defineProperty") (native 32))
  let s := {t.extra.store with functions := [29,30,32,33,34] ++ t.extra.store.functions}
  { nodes := t.nodes ++ [plain.put (key "construct") (native 29),fn,ctor 31,prototypeOf 30,
      fn,fn,ctor 35,prototypeOf 34]
    extra := {t.extra with store := s} }

def abroad (k : Family) : World :=
  let t := (start k).setNode 2 ((((ResourceBuiltin.extraGlobal k).put (key "Reflect") (native 28)).put
    (key "Array") (native 30)).put (key "Test262Error") (native 34) |>.put (key "$262") (fixed (.object 42)))
  let proto : Object := {prototype := some 36}
  let f : Object := {prototype := some 37}
  let remote := (proto.put (key "Function") (native 39)).put (key k.name) (native 40)
  let host := plain.put (key "createRealm") (native 43)
  let envelope := plain.put (key "global") (fixed (.object 38))
  let s := {t.extra.store with functions := [39,40,43] ++ t.extra.store.functions}
  {nodes := t.nodes ++ [{},proto,remote,f.put (key "prototype") (fixed (.object 37)),
      f.put (key "prototype") (fixed (.object 41)),proto.put (key "constructor") (native 40),
      host,fn,envelope]
   extra := {t.extra with store := s}}

theorem disjoint (k : Family) :
    load k (start k) 2 "$262" = some .undef ∧
    load k (abroad k) 2 "$262" = some (.object 42) ∧
    load k (abroad k) 38 k.name = some (.object 40) ∧
    load k (abroad k) 40 "prototype" = some (.object 41) ∧
    load k (abroad k) 3 "prototype" = some (.object 4) ∧ (41 : Nat) ≠ 4 := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩

def write (k : Family) (h : World) (i : ObjectId) (name : String) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set (calls k) h i (key name) v (.object i) 1 | none
  return t

theorem written {k h i name v t} (ok : write k h i name v = some t) :
    Objects.Set (calls k) h i (key name) v (.object i) 1 (.normal true,t) := by
  obtain ⟨⟨out,u⟩,run,last⟩ := Assign.bind_some_iff.mp ok
  cases out with
  | normal b =>
    cases b <;> cases last
    exact set_iff.mpr run
  | _ => cases last

def allocateCtor (h : World) (builtin : ObjectId) (parent : ObjectId) (writable : Bool) :
    ObjectId × World :=
  let i := h.nodes.length
  let func : Object := {prototype := some builtin}
  let proto : Object := {prototype := some parent}
  let (_,u) := h.allocate (func.put (key "prototype") (.data (.object (i+1)) writable false false))
  let (_,t) := u.allocate (proto.put (key "constructor") (native i))
  let s := {t.extra.store with functions := i :: t.extra.store.functions}
  (i,{t with extra := {t.extra with store := s}})

def localRealm : ConstructorRealm.Realm := ⟨0,1⟩
def otherRealm : ConstructorRealm.Realm := ⟨36,37⟩

def defaultProto (r : ConstructorRealm.Realm) : ObjectId :=
  if r.objectPrototype = otherRealm.objectPrototype then 41 else 4

structure Target where
  id : ObjectId
  location : ConstructorRealm.Realm
  apply : Calls Slots

def Target.ops (target : Target) (h : World) : ConstructorRealm.Ops Slots :=
  ⟨target.apply,fun i => if i = target.id then some target.location else none,h.nodes.length⟩

def beginEdits (k : Family) (remote : Bool) : Option (Target × Machine) := do
  let loc := if remote then otherRealm else localRealm
  let h ← if remote then do
      let h ← declare ["other","newTarget","stack"] (abroad k)
      guard (load k h 2 "$262" = some (.object 42))
      guard (load k h 42 "createRealm" = some (.object 43))
      guard (load k h 44 "global" = some (.object 38))
      let t ← GlobalVar.place 2 h (key "other") (.object 38)
      guard (load k t 2 "other" = some (.object 38))
      guard (load k t 38 "Function" = some (.object 39))
      guard (load k t 39 "prototype" = some (.object 37))
      pure t
    else declare ["newTarget","stack"] (start k)
  let (id,t) := allocateCtor h loc.functionPrototype loc.objectPrototype true
  let u ← GlobalVar.place 2 t (key "newTarget") (.object id)
  return (⟨id,loc,calls k⟩,⟨u,3⟩)

theorem origin (k : Family) (remote : Bool) :
    ∃ (target : Target) (m : Machine), beginEdits k remote = some (target,m) ∧
      (target.ops m.heap).realm target.id = some (if remote then otherRealm else localRealm) ∧
      defaultProto target.location = (if remote then 41 else 4) ∧
      load k m.heap 2 "newTarget" = some (.object target.id) ∧ callable m.heap target.id = true := by
  cases k <;> cases remote <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ResourceNewTarget
