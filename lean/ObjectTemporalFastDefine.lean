import ObjectTemporalObservation
import ObjectDefineOwn

/-!
Define distinct accessor properties on a fresh extensible object. Each getter
uses a separate allocation. No data field, prototype, or earlier heap entry
is overwritten while installing the observation hooks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Fast
open Values (Number Text)

def own (g : ObjectId) := Descriptor.accessor (some g) none false false

inductive Install : List Key → Object → World S → Object → World S → Prop where
  | done : Install [] o w o w
  | more : w.heap.node w.heap.nodes.length = none →
      Properties.Applied o k {getter := some (some w.heap.nodes.length)} next →
      Install ks next (w.push {} none) final z → Install (k :: ks) o w final z

def Contains (ks : List Key) (o : Object) (w : World S) :=
  ∀ k ∈ ks, ∃ g, w.heap.node g = some {} ∧ w.internal g = none ∧ o.own k = some (own g)

def Unused (ks : List Key) (o : Object) := ∀ k ∈ ks, o.own k = none

variable {S : Type} {w u z : World S} {o : Object} {k : Key} {ks : List Key}

theorem add (g : ObjectId) (free : o.own k = none) (ok : o.extensible = true) :
    Properties.Applied o k {getter := some (some g)} (o.put k (own g)) := by
  apply Properties.define_iff.mp
  rw [Properties.define,ok,free]
  change some (Properties.install o k (own g)) = _
  unfold Properties.install
  rw [free]
  rfl

theorem unused (g : ObjectId) (no : k ∉ ks) (blank : Unused (k::ks) o) :
    Unused ks (o.put k (own g)) := by
  intro j mem
  have ne : j ≠ k := fun h => no (h ▸ mem)
  rw [Object.own_put_other _ ne]
  exact blank j (.tail _ mem)

structure Installed (ks : List Key) (o : Object) (w : World S) (final : Object) (z : World S) : Prop where
  actions : Install ks o w final z
  heap : w.extendsHeap z
  proto : final.prototype = o.prototype
  complete : Contains ks final z
  kept : ∀ k, k ∉ ks → final.own k = o.own k

theorem install (w : World S) (ok : o.extensible = true) (unique : ks.Nodup)
    (blank : Unused ks o) : ∃ final z, Installed ks o w final z := by
  induction ks generalizing o w with
  | nil =>
    exact ⟨_,_,.done,World.unchanged _,rfl,(fun _ h => by cases h),fun _ _ => rfl⟩
  | cons k ks ih =>
    have split := List.nodup_cons.mp unique
    let g := w.heap.nodes.length
    let new := o.put k (own g)
    let a := w.push {} none
    obtain ⟨fresh,node,slot,wa⟩ := World.push_state w {} none
    obtain ⟨final,z,p⟩ := ih a (o := new) ok split.2 (unused g split.1 blank)
    have defined := add g (blank k (.head _)) ok
    refine ⟨final,z,.more fresh defined p.actions,World.append wa p.heap,p.proto,?_,?_⟩
    · intro j mem
      cases mem with
      | head =>
        obtain ⟨present,later⟩ := p.heap.2 _ _ node
        exact ⟨g,present,later.trans slot,(p.kept _ split.1).trans (Object.own_put _ _ _)⟩
      | tail _ rest => exact p.complete _ rest
    · intro j miss
      have neq : j ≠ k := by intro eq; cases eq; exact miss (.head _)
      exact (p.kept j (fun h => miss (.tail _ h))).trans (Object.own_put_other o neq _)

end JsProof.Objects.Temporal.Fast
