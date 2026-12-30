import Test262TemporalFieldCopyRealm

/-!
An ordinary literal and a function object have different prototype
chains but both have absent option properties. Check the receiver,
read each field in order, create a new result and preserve the original
slot and the earlier heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)

inductive Form where
  | omitted
  | object
  | function
  deriving Lean.ToExpr, DecidableEq

def Form.options : Form → TemporalPrecision.Bag
  | .omitted => .absent
  | .object => .literal []
  | .function => .emptyFunction

def Defaults (w : World S) (j : ObjectId) (m : Form) :=
  (∀ k, TemporalPrecision.Seen w j m.options k) ∧ (∀ k, m.options.lookup k = .undef)

inductive OptionsValue (w : World S) (i : ObjectId) : Form → List V → World S → Prop where
  | none : OptionsValue w i .omitted [.object i] w
  | empty {m} : m ≠ .omitted →
      w.heap.node w.heap.nodes.length = none →
      Defaults (w.push (m.options.object realm 11) none) w.heap.nodes.length m →
      OptionsValue w i m [.object i,.object w.heap.nodes.length] (w.push (m.options.object realm 11) none)

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}
variable {m : Form}

theorem supply (m : Form) (i : ObjectId) (h : Home f w) :
    ∃ args u, OptionsValue w i m args u ∧ w.extendsHeap u := by
  by_cases absent : m = .omitted
  · subst m; exact ⟨_,_,.none,World.unchanged _⟩
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w (m.options.object realm 11) none
  refine ⟨_,_,.empty absent fresh ⟨TemporalPrecision.visible (h.clean.more ext) node,?_⟩,ext⟩
  cases m <;> intro k <;> rfl

structure Receiver (w : World S) (i : ObjectId) (x : Payload) : Prop where
  live : Home x.family w
  ready : Ready realm w x.family i
  value : w.internal i = some x

theorem Receiver.more (h : Receiver w i x) (ext : w.extendsHeap t) : Receiver t i x := by
  obtain ⟨_,_,_,_,node⟩ := h.ready
  exact ⟨h.live.more ext,h.ready.preserved ext,(ext.2 _ _ node).2.trans h.value⟩

structure Called (strict : Bool) (i : ObjectId) (x : Payload) (w : World S) (xs : Bag) (m : Form)
    (j : ObjectId) (y : Payload) (u : World S) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap realm.root realm.fn (site x.family).target
  member : TemporalInvalid.MemberLookup realm (site x.family) w i
  inputs : ∃ args z, w.heap.node w.heap.nodes.length = none ∧
    OptionsValue (w.push (build realm xs) none) w.heap.nodes.length m args z ∧
    TemporalInvalid.Enters (site x.family) z i args ∧ z.internal i = some x ∧
    Stored realm xs w.heap.nodes.length z ∧
    Collected z w.heap.nodes.length xs (order x.family) ∧ z.Created realm.prototype y j u
  prepared : Allowed x.family xs
  changed : Changed xs x y
  distinct : j ≠ i
  ready : Receiver u j y
  retained : Receiver u i x

theorem call (strict : Bool) (m : Form) (h : Receiver w i x) (ok : change x xs = some y) :
    ∃ j u, Called strict i x w xs m j y u ∧ w.extendsHeap u := by
  obtain ⟨checked,edit⟩ := changed ok
  obtain ⟨fresh,node,slot,wt⟩ := World.push_state w (build realm xs) none
  obtain ⟨args,z,opts,tz⟩ := supply m w.heap.nodes.length (h.live.more wt)
  have store : Stored realm xs w.heap.nodes.length z :=
    ⟨(tz.2 _ _ node).1,(tz.2 _ _ node).2.trans slot⟩
  have wz := World.append wt tz
  have active := h.more wz
  obtain ⟨j,u,_,made⟩ := World.created z realm.prototype edit.result.2
  have zu := made.2.2.2.2.2.2
  have wu := World.append wz zu
  have live := h.live.more wu
  rw [← edit.result.1] at live
  have result : Receiver u j y :=
    ⟨live,⟨y,made.2.2.2.1,rfl,edit.result.2,made.2.2.1⟩,made.2.2.2.1⟩
  have apart : j ≠ i := by
    intro eq
    obtain ⟨_,_,_,_,present⟩ := active.ready
    rw [← eq,made.2.1] at present
    cases present
  exact ⟨j,u,⟨h.live.method.resolved strict,h.ready.method h.live.method rfl,
    ⟨args,z,fresh,opts,TemporalInvalid.enters active.ready args,active.value,store,
      collect store active.live.clear _,made⟩,
    checked,edit,apart,result,h.more wu⟩,wu⟩

end JsProof.Test262.TemporalFieldCopy
