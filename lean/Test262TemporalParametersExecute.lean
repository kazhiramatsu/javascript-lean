import Test262TemporalParametersInit
import Test262TemporalParametersDecode

/-!
Use the real constructor for NewTarget. On an own prototype data
property the getter cannot dispatch to user code and the fallback
realm is unreachable. Install slots only after evaluating the raw
arguments, converting the fields and reading the prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)

variable {S : Type} {w u : World S} {e b : Env} {s : Seed} {g : Goal} {h : Helper}
  {r : Realm} {err : TypeErrorInfo} {strict : Bool} {v : Payload} {i : ObjectId} {x : Row}

def ops (calls : Calls S) : ConstructorRealm.Ops S := ⟨calls,fun _ => none,1⟩

def install (calls : Calls S) (w : World S) (ctor : ObjectId) (v : Payload) :
    Option (Objects.Completion ObjectId × World S) := do
  let (.normal p,heap) ← ConstructorRealm.read (ops calls) ctor (fun _ => 0) w.heap | none
  let (i,u) ← ({w with heap} : World S).create (fun _ => p) v
  return (.normal i,u)

def init (calls : Calls S) : NewRequired.Init S ObjectId :=
  fun f ctor raw w => do
    let xs ← convert raw
    let v ← Input.evaluate ⟨f,xs⟩
    install calls w ctor v

structure Constructed (strict : Bool) (r : Realm) (s : Seed) (h : Helper)
    (x : Row) (e : Env) (w : World S) (i : ObjectId) (v : Payload) (u : World S) : Prop where
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (TemporalNewRequired.target h.family)
  callable : r.calls r.ctor = true
  args : Evaluated (.script strict) e w s x.args
  numbers : (constructor h s x).Valid v
  prototype : IntrinsicOwn.Reads w.heap r.ctor ConstructorRealm.protoKey (.object (r.prototype h.family))
  actual : ∀ calls, NewRequired.invoke h.family (some r.ctor) ((x.args.expand s).map Atom.raw)
    w (init calls) = some (.normal i,u)
  created : World.Created w (fun _ => r.prototype h.family) v i u

theorem installed {ctor p : ObjectId}
    (get : IntrinsicOwn.Reads w.heap ctor ConstructorRealm.protoKey (.object p))
    (made : w.create (fun _ => p) v = some (i,u)) (calls : Calls S) :
    install calls w ctor v = some (.normal i,u) := by
  have hit := ConstructorRealm.own_object (op := ops calls) (fallback := fun _ => 0)
    (i := ctor) (j := p) (h := w.heap) (t := w.heap) (get calls)
  rw [install,hit]
  change (w.create (fun _ => p) v).bind _ = _
  rw [made]
  rfl

theorem construct (strict : Bool) (live : Home r err h.family w) (seed : Ready e w s)
    (use : Legal s x.args) (ok : (constructor h s x).evaluate = some v) :
    ∃ i u, Constructed strict r s h x e w i v u ∧ w.extendsHeap u := by
  have valid := TemporalConstruct.valid ok
  have get : IntrinsicOwn.Reads w.heap r.ctor ConstructorRealm.protoKey (.object (r.prototype h.family)) :=
    IntrinsicOwn.HasSlot.read live.1.site.second
  obtain ⟨i,u,made,created⟩ := World.created w (fun _ => r.prototype h.family) valid.2.2.2
  refine ⟨i,u,⟨TemporalBuiltin.resolved strict (.ctor live.1.site.first),live.2,
    eval _ seed use,valid,get,?_,created⟩,created.2.2.2.2.2.2⟩
  intro calls
  have values := converted (xs := x.args.expand s) valid.1
  rw [NewRequired.constructs,init,values]
  change (constructor h s x).evaluate.bind _ = _
  rw [ok]
  exact installed get made calls

end JsProof.Test262.TemporalParameters
