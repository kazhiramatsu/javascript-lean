import ObjectTemporalFastDefine
import ObjectRules

/-!
Branded arguments are converted from their stored payload. A public Get
on the very same heap would dispatch an accessor with this argument as
its receiver. Both statements survive allocating a callback-local object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Fast
open Values (Number Text)

def project (target : Family) (x : Payload) : Option Payload :=
  match target,x with
  | .date,.dateTime d _ => some (.date d)
  | .time,.dateTime _ t => some (.time t)
  | .dateTime,.date d => some (.dateTime d {})
  | .instant,.zonedUTC n => some (.instant n)
  | _,_ => none

inductive Projection : Family → Payload → Payload → Prop where
  | date : Projection .date (.dateTime d t) (.date d)
  | clock : Projection .time (.dateTime d t) (.time t)
  | midnight : Projection .dateTime (.date d) (.dateTime d {})
  | epoch : Projection .instant (.zonedUTC n) (.instant n)

theorem projected {f x y} (ok : project f x = some y) : Projection f x y := by
  unfold project at ok
  split at ok <;> cases ok <;> constructor

/-- Read only the internal slot. This branch neither requests a public
    property nor consults a conversion hook on the argument. -/
def extract (w : World S) (f : Family) (i : ObjectId) :=
  (w.internal i).bind (project f)

structure Guarded (ks : List Key) (w : World S) (i : ObjectId) (x : Payload) : Prop where
  original : w.internal i = some x
  observes : ∀ k ∈ ks, ∃ g, w.heap.node g = some {} ∧ w.internal g = none ∧ g ≠ i ∧
    ∀ call, Get call w.heap i k (.object i) 2 (call g (.object i) [] w.heap)
  selects : ∀ f, extract w f i = project f x

structure Prepared (proto : ObjectId) (ks : List Key) (w : World S)
    (i : ObjectId) (x : Payload) (t : World S) : Prop where
  built : ∃ o u, Installed ks {prototype := some proto} w o u ∧
    i = u.heap.nodes.length ∧ t = u.push o (some x)
  node : ∃ o, t.heap.node i = some o ∧ o.prototype = some proto
  guarded : Guarded ks t i x

variable {S : Type} {proto i : ObjectId} {ks : List Key} {x : Payload} {w u t : World S}

theorem prepare (w : World S) (proto : ObjectId) (x : Payload) (unique : ks.Nodup) :
    ∃ i t, Prepared proto ks w i x t ∧ w.extendsHeap t := by
  let base : Object := {prototype := some proto}
  obtain ⟨o,u,p⟩ := install (o := base) w rfl unique (fun _ _ => rfl)
  obtain ⟨_,node,slot,ut⟩ := World.push_state u o (some x)
  refine ⟨_,_,⟨⟨_,_,p,rfl,rfl⟩,⟨_,node,p.proto⟩,⟨slot,?_,?_⟩⟩,World.append p.heap ut⟩
  · intro k mem
    obtain ⟨g,getter,empty,found⟩ := p.complete k mem
    obtain ⟨kept,same⟩ := ut.2 _ _ getter
    exact ⟨g,kept,same.trans empty,Nat.ne_of_lt (Heap.node_lt getter),
      fun _ => ⟨_,Search.own node found,Objects.Read.getter⟩⟩
  · intro f
    rw [extract,slot]
    rfl

theorem Prepared.after (p : Prepared proto ks w i x u) (later : u.extendsHeap t) :
    Guarded ks t i x := by
  obtain ⟨⟨o,v,events,rfl,rfl⟩,_,_⟩ := p
  obtain ⟨_,node,slot,vu⟩ := World.push_state v o (some x)
  have kept := later.2 _ _ node
  have now := kept.2.trans slot
  refine ⟨now,?_,?_⟩
  · intro k mem
    obtain ⟨g,getter,empty,found⟩ := events.complete k mem
    obtain ⟨present,same⟩ := (World.append vu later).2 _ _ getter
    exact ⟨g,present,same.trans empty,Nat.ne_of_lt (Heap.node_lt getter),
      fun _ => ⟨_,Search.own kept.1 found,Objects.Read.getter⟩⟩
  · intro f
    rw [extract,now]
    rfl

end JsProof.Objects.Temporal.Fast
