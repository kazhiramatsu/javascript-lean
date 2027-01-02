import FlowLinearQuery
import FlowResizeZeroInstance

/-! An own, non-writable constructor pointing to the inherited target
still requires its own define step. Selection records the getter receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open Objects.SpeciesConstructor (ctorKey)
open TypedRABZero.Choice (receiver initial)
open Flow.OrdinaryAccess (get get_iff)
open GeneratorMeta (key)

structure Applied (c : Choice) : Prop where
  ordinary : Trace (fetch (TypedArrayIndex.route ctorKey) .done) () .ordinary ()
  first : initial.node 0 = some receiver
  define : c.own = true →
    Trace (fetch (Objects.Properties.define receiver ctorKey c.fields) .done) () c.shadow ()
  constructor : Trace (get fire 0 ctorKey (.object 0) 4) c.home (.normal (.object c.ctor)) c.home
  getter : Trace (Flow.SpeciesSelection.select selection fire 0) c.home (.normal c.ctor) c.selected
  calls : c.selected.extra.calls = [⟨15,.object c.ctor,[]⟩]
  proto : Trace (get fire c.ctor (key "prototype") (.object c.ctor) 2)
    c.selected (.normal (.object c.proto)) c.selected
  confirms : Trace (test c) c.after (.normal true) c.after
  retained : c.after.node 0 = c.home.node 0

theorem applied_iff : Applied c ↔ c.Applied := by
  have ordinary : Trace (fetch (TypedArrayIndex.route ctorKey) .done) () .ordinary () ↔
      TypedArrayIndex.Classified ctorKey .ordinary := by
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,TypedArrayIndex.classified_iff]
  have define : Trace (fetch (Objects.Properties.define receiver ctorKey c.fields) .done) ()
      c.shadow () ↔ Objects.Properties.Applied receiver ctorKey c.fields c.shadow := by
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,Objects.Properties.define_iff]
  have read (s : Memory) (id : Nat) (k : Objects.Key) (fuel : Nat) (v : Objects.Value) :
      Trace (get fire id k (.object id) fuel) s (.normal v) s ↔
        Objects.Get TypedSpecies.call s id k (.object id) fuel (.normal v,s) := by
    rw [Trace,Flow.VM.execution_iff,get_iff dispatches,Objects.get_iff]
  have selected : Trace (Flow.SpeciesSelection.select selection fire 0) c.home
      (.normal c.ctor) c.selected ↔ Objects.SpeciesConstructor.Selected selection c.home 0
        (.normal c.ctor,c.selected) := by
    rw [Trace,Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff
      (ops:=selection) dispatches,Objects.SpeciesConstructor.run_iff]
  constructor
  · intro h
    exact ⟨ordinary.mp h.ordinary,h.first,fun own => define.mp (h.define own),
      (read ..).mp h.constructor,selected.mp h.getter,h.calls,(read ..).mp h.proto,
      instance_iff.mp h.confirms,h.retained⟩
  · intro h
    exact ⟨ordinary.mpr h.ordinary,h.first,fun own => define.mpr (h.define own),
      (read ..).mpr h.constructor,selected.mpr h.getter,h.calls,(read ..).mpr h.proto,
      instance_iff.mpr h.confirms,h.retained⟩

end JsProof.Test262.ResizeZero
