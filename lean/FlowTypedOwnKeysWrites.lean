import Test262TypedOwnKeys
import FlowTypedOrdinarySteps
import FlowTypedSetStoreHistory

/-! Parent writes act on an ordinary prototype, so even an index like
"3" is an ordinary key there. The receiver's installed keys are checked
separately for ordinary classification before enumeration. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeysComposition
open TypedOwnKeys
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Family)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {f : Factory} {s : Style}
  {family : Family} {le : Bool} {p : TypedOwnKeys.Program}
open TypedArrayOrdinary (Store Action Step Steps base)
open TypedArrayOrdinaryComposition (command command_iff operation operation_eq)
open TypedSetStoreComposition (assertResult assert_iff)
variable {h t : Store} {a : Action} {xs : List Action}

def write : Action → Code Store Unit
  | .detach => command [] .detach
  | .property parent ref op expected =>
    assertResult (operation (base parent) (ref.get []) op) expected

theorem write_iff : Flow.Runs machine (write a) h () t ↔ Step [] h a t := by
  cases a with
  | detach => exact (command_iff (arg:=[]) (a:=.detach)).trans (and_iff_right True.intro)
  | property =>
    rw [write,← Flow.VM.execution_iff]
    apply assert_iff.trans
    rw [Trace,Flow.Linear.trace_iff,operation_eq,TypedArrayOrdinary.effect_iff]
    exact ⟨fun op => .property op,fun ok => by cases ok; assumption⟩

def Changes (h : Store) (xs : List Action) (t : Store) :=
  Trace (Flow.Series.compile write xs) h () t

theorem changes_iff : Changes h xs t ↔ Steps [] h xs t := by
  rw [Changes,Trace,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun q => by cases q; rfl⟩
  | cons x tail ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,rest⟩; exact .cons (write_iff.mp one) (ih.mp rest)
    · intro ok
      cases ok with
      | cons one rest => exact ⟨_,write_iff.mpr one,ih.mpr rest⟩

theorem append {ys : List Action} :
    Changes h (xs ++ ys) t ↔ ∃ u, Changes h xs u ∧ Changes u ys t :=
  Flow.Series.trace_append

end JsProof.Test262.TypedOwnKeysComposition
