import FlowTypedArrayVisits
import Test262TypedImmutableGate

/-! The immutable-only helper rejects an empty roster or an unexpected
factory. The inner stream witnesses both argument order and all checks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableTrial
open Objects.TypedArrays.Immutable (Access World Protection Method)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes zeros)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open ByteConversions (Column)
open TypedArrayFamily (Family Factory Features)
variable {e : Element} {le : Bool} {m : Method} {w : World} {n i : Nat}
  {s t : Bytes} {xs ys : Column} {x : Datum}
open TypedArrayFamily (Visits visits_iff)
open TypedArrayVisits (visit visit_iff)
open TypedImmutableGate (selected)
variable {run : Element → Code Unit Unit} {good desc : Element → Prop} {enabled : Bool}

def Visit (run : Element → Code Unit Unit) (good : Element → Prop) (enabled : Bool) :=
  let kinds := Family.all.elements enabled
  Trace (visit run kinds) () kinds () ∧ ∀ e ∈ kinds, good e

theorem visit_exact (eq : ∀ e, good e ↔ desc e)
    (ok : ∀ e, good e → Trace (run e) () () ()) :
    Visit run good enabled ↔ Visits desc (Family.all.elements enabled) := by
  constructor
  · exact fun out => visits_iff.mpr fun e m => (eq e).mp (out.2 e m)
  · intro out
    have all := fun e m => (eq e).mpr (visits_iff.mp out e m)
    exact ⟨visit_iff.mpr ⟨rfl,fun e m => ok e (all e m)⟩,all⟩

def Suite (run : Bool → Element → Code Unit Unit) (good : Bool → Element → Prop) :=
  ∀ flags : Features, flags.immutable = true → selected flags = [.immutable] ∧
    ∀ le enabled, Visit (run le) (good le) enabled

theorem suite_iff {run : Bool → Element → Code Unit Unit} {good desc : Bool → Element → Prop}
    (eq : ∀ le e, good le e ↔ desc le e)
    (ok : ∀ le e, good le e → Trace (run le e) () () ()) :
    Suite run good ↔ ∀ flags : Features, flags.immutable = true → selected flags = [.immutable] ∧
      ∀ le enabled, Visits (desc le) (Family.all.elements enabled) := by
  constructor
  · intro all flags yes
    obtain ⟨pick,rows⟩ := all flags yes
    exact ⟨pick,fun le enabled => (visit_exact (eq le) (ok le)).mp (rows le enabled)⟩
  · intro all flags yes
    obtain ⟨pick,rows⟩ := all flags yes
    exact ⟨pick,fun le enabled => (visit_exact (eq le) (ok le)).mpr (rows le enabled)⟩

end JsProof.Test262.ImmutableTrial
