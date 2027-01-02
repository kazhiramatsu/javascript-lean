import FlowTypedOwnResizeObserve

/-! Quantify over the host's choice at every resize. On failure use
the old block and evaluate the catch assertion before continuing. No
resource oracle is shared across successive calls. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResizeComposition
open TypedOwnResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open TypedArrayFamily (Family Features)
open Values (Text)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {b : Block} {s : Text}
  {p : TypedOwnResize.Program} {has fixed : Bool} {cs : List Change}
open TypedResizeComposition (adjust adjust_iff)
open TypedGetter (Exact)

def expected (c : Change) (old : Text) (resource : Bool) :=
  if resource then c.success else c.caught old

def Paths (has fixed : Bool) (e : Element) : Block → Text → List Change → Prop
  | _,_,[] => True
  | b,old,c::more =>
    Exact (e.bytes*c.target) ∧
    ∀ resource : Bool, ∃ next,
      Trace (adjust 0 (e.bytes*c.target) resource) b resource next ∧
      Tested has ((region fixed).record e next) (expected c old resource) ∧
      Paths has fixed e next (expected c old resource) more

theorem failed {n : Nat} {t : Block}
    (run : Trace (adjust 0 n false) b false t) : t = b := by
  rw [Trace,Flow.Linear.trace_iff,TypedResizeComposition.adjust_effect] at run
  exact (congrArg Prod.snd (Option.some.inj run)).symm

theorem paths_iff : Paths has fixed e b s cs ↔ Runs has fixed e b s cs := by
  induction cs generalizing b s with
  | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
  | cons c tail ih =>
    rw [Paths]
    constructor
    · rintro ⟨size,run⟩
      obtain ⟨_,grow,read,ok⟩ := run true
      obtain ⟨t,stuck,caught,rest⟩ := run false
      have frozen := failed stuck
      subst t
      exact .step size (adjust_iff.mp grow) (tested_iff.mp read) (ih.mp ok)
        (adjust_iff.mp stuck) (tested_iff.mp caught) (ih.mp rest)
    · intro run
      cases run with
      | step size grow read ok stuck caught rest =>
        refine ⟨size,?_⟩
        intro resource
        cases resource with
        | true => exact ⟨_,adjust_iff.mpr grow,tested_iff.mpr read,ih.mpr ok⟩
        | false => exact ⟨_,adjust_iff.mpr stuck,tested_iff.mpr caught,ih.mpr rest⟩

def schedule (e : Element) (resources : Nat → Bool) : Nat → List Change → Code Block (List Bool)
  | _,[] => .done []
  | i,c::more => (adjust 0 (e.bytes*c.target) (resources i)).bind fun ok =>
      (schedule e resources (i+1) more).bind fun rest => .done (ok::rest)

def requests (resources : Nat → Bool) : Nat → List Change → List Bool
  | _,[] => []
  | i,_::more => resources i :: requests resources (i+1) more

theorem arbitrary (ok : Paths has fixed e b s cs) (resources : Nat → Bool) (i : Nat) :
    ∃ t, Trace (schedule e resources i cs) b (requests resources i cs) t := by
  induction cs generalizing b s i with
  | nil => exact ⟨_,Flow.Linear.trace_iff.mpr rfl⟩
  | cons c tail ih =>
    obtain ⟨_,step,_,rest⟩ := ok.2 (resources i)
    obtain ⟨t,run⟩ := ih rest (i+1)
    refine ⟨t,?_⟩
    rw [schedule,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    exact ⟨_,_,Flow.VM.execution_iff.mp step,
      Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp run,.done⟩⟩

end JsProof.Test262.TypedOwnResizeComposition
