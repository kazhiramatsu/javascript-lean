import FlowTypedColumnPrepare
import Test262TypedNaNCopyInputs

/-! Literal arrays passed to an actual constructor and arrays passed
to a factory use the same writes, but may select different views.
Return the entire update history so later code can quantify over all
admissible byte encodings. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open ByteConversions (Column)
open TypedColumn (Built input)
open TypedColumnPlans (writes writes_iff)
open TypedArrayFactoryComposition (build build_iff followed)
open TypedSearchComposition (source source_iff)
open Flow.Linear (isolate isolate_iff require_iff)
variable {xs ys : Column} {via : Bool}

def load (via : Bool) (xs : Column) (e : Element) (f : Factory) (le : Bool) :
    Code Unit (Column × History) :=
  (source (.list xs)).bind fun _ =>
  (build ((input via xs).sample e).request e f).bind fun view =>
  Flow.Linear.require (view.length = some xs.length) <|
    isolate [] (writes view le 0 xs)

theorem load_iff : Trace (load via xs e f le) () (ys,log) () ↔
    Built via xs ys e f le log := by
  rw [load,followed,source_iff (e:=e)]
  constructor
  · rintro ⟨start,path⟩
    obtain ⟨v,⟨⟩,made,body⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp path)
    obtain ⟨ready,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr made)
    obtain ⟨length,written⟩ := require_iff.mp body
    exact ⟨start,ready,length,writes_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp written).1)⟩
  · intro done
    exact ⟨done.source,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨_,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨done.allocated,rfl⟩),require_iff.mpr
        ⟨done.size,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (writes_iff.mpr done.writes),rfl⟩⟩⟩)⟩

theorem via_factory : load true xs e f le = TypedColumnPlans.prepare xs e f le := rfl

def Stock (e : Element) (le : Bool) (log : History) :=
  Trace (load false (column count) e .passthrough le) () (column count,log) ()

theorem valid (ok : Stock e le log) : Admits Objects.DataViews.Update.word log :=
  (load_iff.mp ok).admits

def construct (e : Element) (le : Bool) : Code Unit Unit :=
  (load false (column count) e .passthrough le).bind fun _ => .done ()

theorem initialized (ok : Stock e le log) : Trace (construct e le) () () () :=
  Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok,.done⟩)

end JsProof.Test262.NaNFlow
