import Test262IntlSnapshotNames
import Test262IntlSnapshotRealm
import Test262IntlResolvedProbe

/-!
Reuse the common property-helper execution model. Even the locale
probe here is an actual mutation, restoration, and deletion. A
missing descriptor is checked on the remaining post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSnapshot
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Snapshot
open Intl.Options (ascii field)
open Classes.WithProperties (trip Probe trip_probe)

def preview (o : Object) (k : String) (v : V) : Object :=
  ((o.put (field k) (.fresh DataProbe.trial)).put (field k) (.fresh v)).erase (field k)

def valid : Object → Tests → Bool
  | _,[] => true
  | o,(k,none)::xs => decide (o.own (field k) = none) && valid o xs
  | o,(k,some expected)::xs =>
    let v := str expected
    decide (o.own (field k) = some (.fresh v)) &&
      decide (GeneratorMeta.trialValue v = some DataProbe.trial) &&
      decide (v ≠ DataProbe.trial) && valid (preview o k v) xs

inductive Observed (i : ObjectId) : Classes.Store → Tests → Classes.Store → Prop where
  | complete : Observed i h [] h
  | absent : h.node i = some o → o.own (field k) = none → Observed i h xs t →
      Observed i h ((k,none)::xs) t
  | check : GeneratorMeta.trialValue (str x) = some trial → str x ≠ trial →
      (∀ call, Probe call h i (field k) (str x) trial true u) →
      Observed i u xs t → Observed i h ((k,some x)::xs) t

theorem observed {h : Classes.Store} {o : Object} {i xs}
    (node : h.node i = some o) (ok : valid o xs = true) :
    ∃ t, Observed i h xs t := by
  induction xs generalizing o h with
  | nil => exact ⟨_,.complete⟩
  | cons head rest ih =>
    obtain ⟨k,expected⟩ := head
    cases expected with
    | none =>
      rw [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨_,tail⟩ := ih node ok.2
      exact ⟨_,.absent node ok.1 tail⟩
    | some x =>
      dsimp only [valid] at ok
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq,decide_eq_true_eq] at ok
      have next : (trip h i o (field k) (str x) DataProbe.trial true).node i =
          some (preview o k (str x)) :=
        Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node _) _) _
      obtain ⟨_,tail⟩ := ih next ok.2
      exact ⟨_,.check ok.1.1.2 ok.1.2 (fun call => trip_probe call node ok.1.1.1 _) tail⟩

def start (f : Family) : Classes.Store := ⟨(made f).2.nodes,{}⟩
def data (nu : Text) : Payload := ⟨ascii "en-US",nu⟩

structure Probed (f : Family) : Prop where
  initialized : Setup f true
  reached : Reaches f (made f).2
  read : ∀ nu, Returned f true (data nu) (active f) (made f).1 (start f)
  probes : ∀ nu, ∃ t, Observed (start f).nodes.length
    (afterwards f true (data nu) (start f)) (proposals f) t

theorem probed (f : Family) : Probed f := by
  have init := setup f true
  have runs := fun nu => returned f true (data nu) init.initialized (start f)
  refine ⟨init,init.layout.reaches,runs,?_⟩
  intro nu
  exact observed (runs nu).result (by cases f <;> rfl)

end JsProof.Test262.IntlSnapshot
