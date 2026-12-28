import Test262WeakTargetSetup

/-!
Resolve the target argument after evaluation of the source array.
Reflect.construct first checks both constructors, then reads length and
index zero via the ordinary object operations. No weak constructor gate
or prototype lookup can run before these reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)

def constructible (s : State) (i : ObjectId) :=
  s.ordinary.contains i || s.hook.any (fun b => b.wrapper == i)

def actor (s : State) : Target → Option ObjectId
  | .builtin => some ObjectBox.Brand.ordinary.ctor
  | .localName x => do
    let i ← KeyedTable.bound s.user x
    guard (constructible s i)
    return i

def Targeted (s : State) (i : ObjectId) : Target → Prop
  | .builtin => ObjectBox.Brand.ordinary.ctor = i
  | .localName x => ObjectBox.lookup s.user.heap x = some (.object i) ∧ constructible s i = true

def ready (s : State) (r : Request) : Option (V × ObjectId × State) := do
  let (v,t) ← eval s.user r.arg
  let (.object array,u) ← KeyedTable.dense t [v] | none
  let z := {s with user := u}
  let id ← actor z r.newTarget
  verifyRead u.heap array Assign.lengthKey (num 1)
  verifyRead u.heap array (Assign.indexKey 0) v
  guard (WeakLife.gate u r.brand true v)
  return (v,id,z)

def Ready (s : State) (r : Request) (v : V) (i : ObjectId) (t : State) :=
  ∃ u array z o, WeakLife.Evaluated s.user v u r.arg ∧
    KeyedTable.dense u [v] = some (.object array,z) ∧
    u.heap.node array = none ∧ z.heap.node array = some o ∧ Arrays.lengthOf o = some (1,true) ∧
    t = {s with user := z} ∧ Targeted t i r.newTarget ∧
    Constructors.reflectConstructGate .ordinary .ordinary = .proceed ∧
    ClassBoxed.Data z.heap array Assign.lengthKey (num 1) ∧
    ClassBoxed.Data z.heap array (Assign.indexKey 0) v ∧
    WeakLife.valid z v r.brand = true

variable {s t : State} {target : Target} {v : V} {id : ObjectId} {r : Request}

theorem targeted (ok : actor s target = some id) : Targeted s id target := by
  cases target with
  | builtin => exact Option.some.inj ok
  | localName =>
    obtain ⟨_,known,more⟩ := unpack ok
    obtain ⟨_,valid,done⟩ := unpack more
    cases done
    exact ⟨WeakLife.known known,guarded valid⟩

theorem prepared (ok : ready s r = some (v,id,t)) : Ready s r v id t := by
  obtain ⟨⟨_,_⟩,eval,more⟩ := unpack ok
  obtain ⟨⟨a,_⟩,dense,more⟩ := unpack more
  cases a with
  | object =>
    obtain ⟨_,chosen,more⟩ := unpack more
    obtain ⟨⟨⟩,length,more⟩ := unpack more
    obtain ⟨⟨⟩,item,more⟩ := unpack more
    obtain ⟨_,checked,done⟩ := unpack more
    cases done
    obtain ⟨fresh,_,node,len,_⟩ := KeyedTable.dense_own dense
    exact ⟨_,_,_,_,WeakLife.evaluated eval,dense,fresh,node,len,rfl,targeted chosen,rfl,
      KeyedTable.verify_iff.mp length,KeyedTable.verify_iff.mp item,
      (Bool.and_eq_true_iff.mp (guarded checked)).2⟩
  | _ => cases more
end JsProof.Test262.WeakTarget
