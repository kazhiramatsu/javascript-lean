import Test262TemporalPartialAccess
import Test262TemporalFast
import Test262IntrinsicOwnMaterialize

/-!
Project the original descriptor table by key without invoking an accessor.
The loop allocates a different closure for each name. Redefining an
existing getter retains its configurability. A previously missing
property is created with the default false attributes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Op Live Ready)
open TemporalPartialAccess (replace Outside)


def oldSlot : Option Descriptor → Bool
  | none | some (.accessor (some _) none false true) => true
  | _ => false

def updated (d : Option Descriptor) (g : ObjectId) :=
  Descriptor.accessor (some g) none false d.isSome

def OpenFields (ks : List Key) (o : Object) :=
  o.extensible = true ∧ ∀ k ∈ ks, oldSlot (o.own k) = true

def Saved (proto : ObjectId) (o : Object) (k : Key) :=
  (o.own k).map (IntrinsicOwn.materialize proto)

theorem saved (proto : ObjectId) (o : Object) (k : Key) :
    (Saved proto o k).map (fun x => x.own IntrinsicOwn.Part.getter.key) =
      (o.own k).map (fun d => (IntrinsicOwn.contents d .getter).map Descriptor.fresh) := by
  unfold Saved
  cases o.own k with
  | none => rfl
  | some d => exact congrArg some (IntrinsicOwn.materialized _ _ _)

variable {ks : List Key} {k : Key} {o : Object} in
theorem write (g : ObjectId) (h : OpenFields (k :: ks) o) :
    Properties.Applied o k {getter := some (some g)}
      (Properties.install o k (updated (o.own k) g)) := by
  apply Properties.define_iff.mp
  have ok := h.2 k (.head _)
  rw [Properties.define,h.1]
  cases s : o.own k with
  | none => rfl
  | some d =>
    rw [s] at ok
    unfold oldSlot at ok
    split at ok
    · contradiction
    · next eq => cases eq; rfl
    · contradiction

inductive Setup : List Key → Object → World S → Object → World S → Prop where
  | nil : Setup [] o w o w
  | step : w.heap.node w.heap.nodes.length = none →
      Properties.Applied o k {getter := some (some w.heap.nodes.length)} next →
      Setup ks next (w.push {} none) final t → Setup (k :: ks) o w final t

structure Installed (ks : List Key) (o : Object) (w : World S) (result : Object) (t : World S) : Prop where
  steps : Setup ks o w result t
  ext : w.extendsHeap t
  outside : ∀ k, k ∉ ks → result.own k = o.own k
  inside : ∀ k ∈ ks, ∃ g, w.heap.node g = none ∧ t.heap.node g = some {} ∧
    result.own k = some (updated (o.own k) g)

variable {ks : List Key} {o : Object} in
theorem configure (w : World S) (h : OpenFields ks o) (uniq : ks.Nodup) :
    ∃ final t, Installed ks o w final t := by
  induction ks generalizing o w with
  | nil => exact ⟨_,_,.nil,World.unchanged _,fun _ _ => rfl,fun _ m => by cases m⟩
  | cons k ks ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp uniq
    let g := w.heap.nodes.length
    let next := Properties.install o k (updated (o.own k) g)
    have step := write g h
    have same : ∀ j ∈ ks, next.own j = o.own j := by
      intro j m
      exact step.frame.2.2 j (fun eq => no (eq ▸ m))
    have ready : OpenFields ks next := by
      refine ⟨step.frame.2.1.trans h.1,?_⟩
      intro j m
      rw [same _ m]
      exact h.2 _ (.tail _ m)
    obtain ⟨free,node,_,wu⟩ := World.push_state w {} none
    obtain ⟨_,_,p⟩ := ih (w.push {} none) ready rest
    refine ⟨_,_,.step free step p.steps,World.append wu p.ext,?_,?_⟩
    · intro j miss
      have neq : j ≠ k := by intro eq; cases eq; exact miss (.head _)
      exact (p.outside j (fun m => miss (.tail _ m))).trans (step.frame.2.2 j neq)
    · intro j m
      cases m with
      | head =>
        exact ⟨g,free,(p.ext.2 _ _ node).1,
          (p.outside k no).trans (Properties.install_own _ _ _)⟩
      | tail _ m =>
        obtain ⟨b,empty,hit,own⟩ := p.inside j m
        refine ⟨b,?_,hit,own.trans (by rw [same _ m])⟩
        cases old : w.heap.node b with
        | none => rfl
        | some x =>
          have present := (wu.2 _ _ old).1
          rw [empty] at present
          cases present

end JsProof.Test262.TemporalZonePrototype
