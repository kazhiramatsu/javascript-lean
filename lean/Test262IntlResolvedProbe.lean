import ObjectIntlResolved
import Test262DataProbe
import Test262ClassProbe
import Test262GeneratorMetaProbe

/-!
The helper checks a visible own data property. Its trial write is
restored and its successful deletion is retained for the next call.
The validation shortcut never inspects the unknown locale value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResolved
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl.Options.Record (Agrees localeKey)
open Classes.WithProperties (trip Probe trip_probe)

abbrev Requests := List (Text × V)

def valid : Object → Requests → Bool
  | _,[] => true
  | o,(k,v)::rest =>
    let name := Key.string k
    decide (name ≠ localeKey) && decide (o.own name = some (.fresh v)) &&
      decide (GeneratorMeta.trialValue v = some DataProbe.trial) &&
      decide (v ≠ DataProbe.trial) && valid (o.erase name) rest

inductive Tested (i : ObjectId) : Classes.Store → Requests → Classes.Store → Prop where
  | done : Tested i h [] h
  | step : GeneratorMeta.trialValue v = some test → v ≠ test →
      (∀ call, Probe call h i (.string k) v test true t) →
      Tested i t rs u → Tested i h ((k,v)::rs) u

theorem following {o p : Object} (same : Agrees o p) (k : Key) (v test : V) :
    Agrees (((o.put k (.fresh test)).put k (.fresh v)).erase k) (p.erase k) := by
  intro other notLocale
  by_cases here : other = k
  · rw [here,Object.own_erase,Object.own_erase]
  · rw [Object.own_erase_other _ here,Object.own_erase_other _ here,
      Object.own_put_other _ here,Object.own_put_other _ here]
    exact same _ notLocale

theorem verifiedProbes {o p : Object} {h : Classes.Store} {i : ObjectId} {rs}
    (node : h.node i = some o) (same : Agrees o p) (ok : valid p rs = true) :
    ∃ t, Tested i h rs t := by
  induction rs generalizing o p h with
  | nil => exact ⟨_,.done⟩
  | cons r rs ih =>
    obtain ⟨k,v⟩ := r
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
    let name := Key.string k
    let changed := o.put name (.fresh DataProbe.trial)
    let restored := changed.put name (.fresh v)
    have next : (trip h i o name v DataProbe.trial true).node i = some (restored.erase name) :=
      Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node changed) restored) _
    have owned := (same name ok.1.1.1.1).trans ok.1.1.1.2
    obtain ⟨last,tail⟩ := ih next (following same name v DataProbe.trial) ok.2
    exact ⟨last,.step ok.1.1.2 ok.1.2 (fun call => trip_probe call node owned _) tail⟩

end JsProof.Test262.IntlResolved
