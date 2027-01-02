import JModelScriptBreakWalk

/-!
Discard only the visited-key log. The break target and value travel
through the loop and are discharged by the matching label. The subsequent
comparison can then complete normally or raise the test failure token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ScriptBreakClose
open Test262 Test262.LabelBreak ScriptBreakWalk
open GeneratorMeta (num V)
open AnnexEvalComposition (Trace bind_iff done_iff)
variable {p : LabelBreak.Program} {s t : LabelBreak.State} {r : TryFlow.Result V}

def closed (p : LabelBreak.Program) : TryFlowComposition.Block LabelBreak.State V :=
  JumpRoute.label "lbl" (fun _ => (visit p).bind fun a => .done a.2) []

theorem closed_iff (bound : p.offset + p.left ≤ 2^53) :
    Trace (closed p) (before p) r t ↔
      r = .normal (some (num (p.offset+p.left))) ∧ t = after p := by
  rw [closed,JumpRoute.label_iff]
  constructor
  · rintro ⟨u,left,handled⟩
    obtain ⟨⟨keys,out⟩,mid,visited,done⟩ := bind_iff.mp left
    obtain ⟨_,rfl,rfl⟩ := (first_only bound).mp visited
    obtain ⟨rfl,rfl⟩ := done_iff.mp done
    cases handled with
    | accepted => exact ⟨rfl,rfl⟩
    | passed bad => cases bad rfl
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,bind_iff.mpr ⟨([key₁],_),_,(first_only bound).mpr ⟨rfl,rfl,rfl⟩,
      done_iff.mpr ⟨rfl,rfl⟩⟩,.accepted⟩

def compare (p : LabelBreak.Program) : TryFlowComposition.Block LabelBreak.State V :=
  .read fun u => if passes p u then .done (.normal (some .undef))
    else .done (.thrown (.object 2))

theorem compare_iff : Trace (compare p) s r t ↔ verify p s = some (r,t) := by
  rw [Trace,Flow.Linear.trace_iff,compare,Flow.Linear.effect,verify,TryFlow.condition]
  cases flag : passes p s <;> rfl

def scriptPlan (p : LabelBreak.Program) : TryFlowComposition.Block LabelBreak.State V :=
  (closed p).bind fun
    | .normal _ => compare p
    | other => .done other

theorem run_iff (bound : p.offset + p.left ≤ 2^53) :
    Trace (scriptPlan p) (before p) r t ↔ scriptRun p = some (r,t) := by
  rw [scriptPlan,bind_iff,scriptRun,(exactly_one bound).2]
  constructor
  · rintro ⟨out,mid,first,last⟩
    obtain ⟨rfl,rfl⟩ := (closed_iff bound).mp first
    exact compare_iff.mp last
  · intro h
    exact ⟨_,_,(closed_iff bound).mpr ⟨rfl,rfl⟩,compare_iff.mpr h⟩

theorem failed (bound : p.offset + p.left ≤ 2^53) (bad : passes p (after p) = false) :
    Trace (scriptPlan p) (before p) (.thrown (.object 2)) (after p) := by
  rw [scriptPlan,bind_iff]
  refine ⟨_,_,(closed_iff bound).mpr ⟨rfl,rfl⟩,?_⟩
  change Trace (compare p) (after p) _ _
  rw [Trace,Flow.Linear.trace_iff,compare,Flow.Linear.effect,bad]
  rfl

end JsProof.JSCert.Registered.ScriptBreakClose
