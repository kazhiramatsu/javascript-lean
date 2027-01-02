import FlowTypedWithResizeLayout
import FlowTypedRangeLookup

/-! Insert the resize at the hook selected by the original call.
Both length reads use the same hook log as the conversion trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResizeComposition
open TypedWithResize
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Admits Update replay)
open TypedArrayStates (targetId bufferId target)
open TypedTracking (Shape snap layout witness)
open TypedSetGate (isBig)
open GeneratorMeta (V)
open Flow.Linear (Code effect require)
open Flow.TypedRanges (Decision)
open DataViewFlow (Trace)
variable {a : TypedWithResize.Profile} {p : TypedWithResize.Program} {q : Decision}
  {e : Element} {le : Bool} {mem : Bytes} {log : Objects.DataViews.History}
open TypedIntrinsic (dispatch dispatches)
open Flow.TypedRanges (replacement replacement_iff)
abbrev Mem := TypedWithResize.Memory
def initial := TypedWithResize.start

def inert : Objects.Calls (List TypedWithResize.Event) := fun _ _ _ h => (.typeError,h)

def hook (p : TypedWithResize.Program) (fn self : V) (args : List V) :
    Code Mem (Objects.Completion V) :=
  .read fun h =>
    require (fn = .object 2 ∧ self = .object 1 ∧ args = [] ∧ h.extra = [] ∧
        p.shape.next ≤ p.shape.maximum) <|
    .write (resized p h) (.done (.normal (.primitive (returned p))))

theorem hook_effect (p : TypedWithResize.Program) (fn self : V) (args : List V) (h : Mem) :
    effect (hook p fn self args) h = (coerce p).call h fn self args := by
  rw [hook,effect,Flow.Linear.require_eq]
  dsimp only [coerce]
  apply Flow.Linear.continue_eq
  intro; rfl

def casts (p : TypedWithResize.Program) :
    Flow.Coercion.Methods (List TypedWithResize.Event) Empty Empty :=
  { TypedTransferPlans.methods (dispatch inert) (fun v => decide (v = .object 2))
    with call:=hook p }

theorem models (p : TypedWithResize.Program) :
    Flow.Coercion.Models Flow.Linear.machine (casts p) (coerce p) := by
  refine ⟨(TypedTransferPlans.methods_ok (dispatches inert)
    (fun v => decide (v = .object 2))).get,fun _ _ => rfl,?_⟩
  intro fn self args h out t
  rw [casts,Flow.Linear.runs_iff]
  exact (congrArg (· = some (out,t)) (hook_effect p fn self args h)).to_iff

def port (p : TypedWithResize.Program) :=
  TypedReplacementComposition.port (current p) (casts p) (isBig p.family)

theorem port_ok (p : TypedWithResize.Program) :
    Flow.TypedRanges.Models (port p) (machine p) :=
  TypedReplacementComposition.models (models p) _ _

def Selection (a : TypedWithResize.Profile) (p : TypedWithResize.Program) (q : Decision) :=
  let post := resized p initial
  p.shape.fits ∧ p.family ≠ .all ∧
  Trace (replacement (port p) (index p) (value p)) initial (.normal q) post ∧
  Trace (hook p (.object 2) (.object 1) []) initial (.normal (.primitive (returned p))) post ∧
  post.extra.length = 1 ∧
  Trace (port p).check initial (some p.shape.count) initial ∧
  Trace (port p).check post (some p.shape.next) post ∧
  ∀ e ∈ kinds a p.family true, accepts a p q e = true

theorem check_iff {h : Mem} {n : Nat} :
    Trace (port p).check h (some n) h ↔ (machine p).check h = some n := by
  rw [Trace,Flow.Linear.trace_iff,(port_ok p).check,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl]

theorem selection_iff : Selection a p q ↔ Selected a p q := by
  rw [Selection]
  dsimp only
  rw [check_iff,check_iff]
  constructor
  · rintro ⟨fits,single,ran,hooked,count,earlier,later,all⟩
    rw [Trace,Flow.Linear.trace_iff,hook_effect] at hooked
    exact ⟨fits,single,(replacement_iff (port_ok p)).mp ran,hooked,count,earlier,later,all⟩
  · intro old
    exact ⟨old.legal,old.family,(replacement_iff (port_ok p)).mpr old.conversion,
      by rw [Trace,Flow.Linear.trace_iff,hook_effect]; exact old.callback,
      old.count,old.before,old.after,old.each⟩

end JsProof.Test262.TypedWithResizeComposition
