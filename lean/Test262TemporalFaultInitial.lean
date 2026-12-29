import Test262TemporalFaultCheck

/-!
A receiver carries the original calendar and zone in addition to the
UTC instant. Reading the local day must recover the civil fields even
when the wall clock differs from UTC. A throwing call allocates no
replacement receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

structure Base where
  value : DateValue
  origin : Input
  id : ObjectId

structure Ready (r : Realm) (p : Params) (x : Base) (w : World S) : Prop where
  solved : Resolved (prepared p x.origin) p.system p.kind x.value
  adjusted : valid p x.value x.origin
  node : w.heap.node x.id = some {prototype := some (r.prototype p.kind.family)}
  slot : w.internal x.id = some (payload p x.value x.origin)
  brand : w.slots x.id p.kind.family

variable {S : Type} {w u : World S} {r : Realm} {p : Params} {x : Base}

theorem Ready.kept (h : Ready r p x w) (ex : w.extendsHeap u) : Ready r p x u := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨h.solved,h.adjusted,node,slot.trans h.slot,?_⟩
  rw [World.slots,slot]
  exact h.brand

theorem Ready.lookup (h : Ready r p x w) (live : Live r p w) :
    ∀ call, Get call w.heap x.id (GeneratorMeta.key "with") (.object x.id) 2
      (.normal (.object r.fn),w.heap) := by
  intro call
  obtain ⟨obj,node,own⟩ := live.global.site.method
  exact ⟨_,Search.parent h.node rfl rfl (.own node own),Objects.Read.data⟩

theorem Ready.entered (h : Ready r p x w) (args : List Objects.Value)
    (next : ObjectId → List Objects.Value → Heap S → Option (Outcome S Unit)) :
    enter w.slots (.require p.kind.family) (.object x.id) args w.heap next =
      next x.id args w.heap := accepted h.brand _ _ _

theorem Ready.back (h : Ready r p x w) :
    (localDay x.origin (payload p x.value x.origin)).bind x.value.calendarYear.atDay =
      some (x.value.place.month,x.value.place.day) := by
  have atDay := h.solved.projection.inverse
  rw [h.solved.projection.localDay] at atDay
  have out := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h.adjusted).2).2).2
  rw [of_decide_eq_true out]
  exact atDay

def Bound (strict : Bool) (global : Object) (k : CalendarYear.Kind) (i : ObjectId) :=
  let g := TopLevel.Goal.script strict
  let key := GeneratorMeta.key (receiver k)
  ∃ a b : TopLevel.Env,
    (TopLevel.Env.mk global []).declare g key .constant = some a ∧
    a.read g key = none ∧ a.initialize key (.object i) = some b ∧
    b.read g key = some (.object i)

theorem bound (strict : Bool) (global : Object) (k : CalendarYear.Kind) (i : ObjectId) :
    Bound strict global k i := by
  cases k <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩

structure Started (strict : Bool) (global : Object) (r : Realm) (p : Params)
    (w : World S) (x : Base) (u : World S) : Prop where
  factory : TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory
  build : ∃ i t, Made r x.origin w i t ∧
    t.create r.prototype (payload p x.value x.origin) = some (x.id,u) ∧
    World.Created t r.prototype (payload p x.value x.origin) x.id u
  boundName : Bound strict global p.kind x.id
  ready : Ready r p x u
  kept : w.extendsHeap u

theorem start {v : DateValue} {b : Input} (strict : Bool) (global : Object)
    (live : Live r p w)
    (created : createDate p.system p.kind b.fields = some v) (ok : valid p v b) :
    ∃ id u, Started strict global r p w ⟨v,b,id⟩ u := by
  obtain ⟨args,settings⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,t,made⟩ := make (r := r) live.clean (Bool.and_eq_true_iff.mp args).1
  have hit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp settings).2).1
  obtain ⟨id,u,act,new⟩ := World.created t r.prototype hit
  have witness := new
  obtain ⟨_,_,node,slot,brand,_,ex⟩ := witness
  rw [family] at node brand
  exact ⟨id,u,live.lookup strict,⟨i,t,made,act,new⟩,bound strict global p.kind id,
    ⟨(Civil.created created).2,ok,node,slot,brand⟩,World.append made.kept ex⟩

end JsProof.Test262.TemporalFault
