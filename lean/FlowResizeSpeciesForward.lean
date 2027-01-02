import FlowResizeSpeciesBuilder

/-! The selected constructor receives the requested element count.
Its memory initially reports the old capacity and reloads the resized
capacity only after returning from the derived constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSpecies (family selected marked completed factory superCall after)
open TypedRABSlice (current verdict output)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedResizeComposition (adjust adjust_iff)
variable {bytes : Nat} {d : Bool}
open TypedSpecies (resultId)

def produce (r : Region) (e : Element) (b t : Block) (n bytes : Nat) :=
  Flow.TypedSpecies.produce (factory e n b.size t.size) fire (build e n b bytes)
    (current r e b) (.size n)

structure Forwarded (r : Region) (e : Element) (b t : Block) (n bytes : Nat)
    (d : Bool) : Prop where
  species : Trace (Flow.SpeciesSelection.select TypedSpecies.selection fire 0)
    (family d) (.normal 2) (selected d)
  calls : (selected d).extra.calls = [⟨15,.object 2,[]⟩]
  entered : (factory e n b.size t.size).load (selected d) 0 = .live b.size
  base : Trace (superCtor e n 2 (.size n)) (selected d) (.normal (.object resultId)) (selected d)
  hook : Trace (adjust 0 bytes true) b true t
  returned : Trace (produce r e b t n bytes) (family d) (.normal (fresh e n)) (completed d)
  loaded : (factory e n b.size t.size).load (completed d) 0 = .live t.size

theorem forwarded_iff : Forwarded r e b t n bytes d ↔
    TypedRABSpecies.Forwarded r e b t n bytes d := by
  have choice : Trace (Flow.SpeciesSelection.select TypedSpecies.selection fire 0)
      (family d) (.normal 2) (selected d) ↔ Objects.SpeciesConstructor.Selected
        TypedSpecies.selection (family d) 0 (.normal 2,selected d) := by
    rw [Trace,Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff
      (ops:=TypedSpecies.selection) dispatches,Objects.SpeciesConstructor.run_iff]
  constructor
  · intro h
    have hook := adjust_iff.mp h.hook
    exact ⟨rfl,choice.mp h.species,h.entered,(super_iff (bytes:=b.size)).mp
      (Flow.VM.execution_iff.mp h.base),hook,by cases hook; rfl,
      (Flow.TypedSpecies.produced dispatches (builder_iff h.hook)).mp h.returned,h.loaded⟩
  · intro h
    have hook := adjust_iff.mpr h.hook
    exact ⟨choice.mpr h.species,(TypedRABSpecies.choice d).2,h.entered,
      Flow.VM.execution_iff.mpr (super_iff.mpr h.base),hook,
      (Flow.TypedSpecies.produced dispatches (builder_iff hook)).mpr h.returned,h.loaded⟩

end JsProof.Test262.ResizeSpecies
