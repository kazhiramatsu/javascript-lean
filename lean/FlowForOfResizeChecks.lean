import FlowForOfResizeSeed
import Test262ForOfResizeScript

/-!
The observer separately checks the requested change and the expected
exit. A protocol TypeError can discharge only a scenario without a value
expectation and only if a request occurred. Apply the observers in the
order of the source and over the full element family.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}
open ForOf.Resize (Visits Ready Effect Seed initial array scalar load observed)
open TypedResizeComposition (adjust adjust_iff)
open TypedArrayResize (format)
open ForOf.Resize (check checkAt accepted Measured Confirmed constructors kinds)
variable {ps : ForOf.Resize.Program}

def exitCheck (p : Scenario) (r : Final World) : Query.Op Unit :=
  match p.expected,r.why with
  | some xs,.exhausted => require (r.state.values = xs) (.done ())
  | none,.protocol .typeError => insist r.state.changed (.done ())
  | _,_ => .blocked "unexpected loop exit"

def observe (p : Scenario) (r : Final World) : Query.Op Unit :=
  insist (decide (r.state.changed = p.request.isSome)) (exitCheck p r)

theorem observed_iff :
    Query.eval (observe p r) = some () ↔ accepted p r = true := by
  rw [observe,Query.require_iff,accepted,Bool.and_eq_true]
  apply and_congr Iff.rfl
  unfold exitCheck
  cases p.expected <;> cases r.why
  all_goals try dsimp only
  all_goals first
    | rw [← Query.trace,Flow.VM.execution_iff,require_iff,decide_eq_true_eq]
      exact ⟨And.left,fun h => ⟨h,.done⟩⟩
    | solve | constructor <;> intro h <;> cases h
    | rename_i err
      cases err <;> dsimp only <;> first
        | rw [Query.require_iff]
          exact ⟨And.left,fun h => ⟨h,rfl⟩⟩
        | constructor <;> intro h <;> cases h

def step (p : Scenario) (e : Element) : Query.Op Unit :=
  (evaluate p e).bind (observe p)

theorem step_iff (p : Scenario) (e : Element) :
    Query.eval (step p e) = some () ↔ checkAt p e = true := by
  rw [step,Query.bind,evaluate_eq,checkAt]
  cases ForOf.Resize.evaluate p e with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some r => exact observed_iff

theorem measured (tr : Trace (step p e) () () ()) :
    ∃ r n, Trace (evaluate p e) () r () ∧ Trace (observe p r) () () () ∧
      Measured p e r n ∧
      Execution (machine p e) [] (n+1) .undef (ForOf.Resize.start e) r := by
  obtain ⟨r,⟨⟩,ran,ok⟩ := bind_iff.mp tr
  have eq := Query.trace.mp ran
  rw [evaluate_eq] at eq
  obtain ⟨n,proof⟩ := ForOf.Resize.measured eq (observed_iff.mp (Query.trace.mp ok))
  exact ⟨r,n,ran,ok,proof,(ForOfComposition.execution_iff (model ..)).mpr proof.2.2.1⟩

def all (p : Scenario) := Flow.Series.compile (step p) kinds

theorem all_iff (p : Scenario) :
    Query.eval (all p) = some () ↔ kinds.all (checkAt p) = true :=
  Query.every (step_iff p) kinds

def run (ps : ForOf.Resize.Program) : Query.Op Unit :=
  insist (!ps.isEmpty) (Flow.Series.compile all ps)

theorem check_iff (ps : ForOf.Resize.Program) :
    check ps = true ↔ Trace (run ps) () () () := by
  rw [Trace,Query.trace,run,Query.require_iff,Query.every all_iff,check,Bool.and_eq_true]

theorem verified_iff :
    Trace (run ps) () () () ↔ ForOf.Resize.Verified ps :=
  (check_iff ps).symm.trans (ForOf.Resize.check_iff ps)

theorem selected (tr : Trace (run ps) () () ()) (mem : p ∈ ps) (e : Element) :
    Trace (step p e) () () () :=
  Query.trace.mpr ((step_iff ..).mpr ((ForOf.Resize.checkAt_iff ..).mpr
    ((verified_iff.mp tr).2 p mem e)))

end JsProof.Test262.ForOfResizeComposition
