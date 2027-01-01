import FlowTypedSpeciesLoop
import FlowSeries

/-! A command may use the callback frame internally. Restoring it on
every exit makes the parent heap the only state crossing a statement
boundary, including the split of any finite command list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesComposition
open TypedSpecies
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {u z : Loop}
variable {C : Type} {step : C → Task Unit} {xs ys : List C}

def Trace (step : C → Task Unit) (s : Memory) (xs : List C) (t : Memory) :=
  Flow.VM.Trace expand (Flow.VM.start (Flow.Series.compile step xs) (s,idle))
    (Flow.VM.start (.done ()) (t,idle))

def Restores (step : C → Task Unit) :=
  ∀ {c s t u v}, Flow.Runs vm (step c) (s,u) () (t,v) → u = v

theorem restored (ok : Restores step)
    (run : Flow.Runs vm (Flow.Series.compile step xs) (h,u) () (t,z)) : u = z := by
  induction xs generalizing h u with
  | nil => exact congrArg Prod.snd (Flow.Series.empty.mp run)
  | cons c xs ih =>
    obtain ⟨⟨_,_⟩,head,rest⟩ := Flow.Series.cons.mp run
    exact (ok head).trans (ih rest)

theorem append_iff (ok : Restores step) :
    Trace step h (xs ++ ys) t ↔ ∃ mid, Trace step h xs mid ∧ Trace step mid ys t := by
  rw [Trace,Flow.Series.trace_append]
  constructor
  · rintro ⟨⟨s,v⟩,first,last⟩
    have same := restored ok (Flow.VM.execution_iff.mp first)
    subst v
    exact ⟨s,first,last⟩
  · exact fun ⟨s,first,last⟩ => ⟨(s,idle),first,last⟩

theorem nil_iff : Trace step h [] t ↔ h = t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Series.empty]
  exact ⟨fun eq => congrArg Prod.fst eq,fun eq => eq ▸ rfl⟩

theorem cons_iff {c : C} (ok : Restores step) :
    Trace step h (c :: xs) t ↔
    ∃ mid, Flow.Runs vm (step c) (h,idle) () (mid,idle) ∧ Trace step mid xs t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Series.cons]
  constructor
  · rintro ⟨⟨s,v⟩,first,last⟩
    have same := ok first
    subst v
    exact ⟨s,first,Flow.VM.execution_iff.mpr last⟩
  · exact fun ⟨s,first,last⟩ => ⟨(s,idle),first,Flow.VM.execution_iff.mp last⟩

end JsProof.Test262.TypedSpeciesComposition
