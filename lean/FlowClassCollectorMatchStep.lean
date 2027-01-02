import FlowClassCollectorCommit

/-! Each relational step from a well-formed loop input is accepted by the bounded checker. The small bound is obtained from the parser below. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

def Safe : Option Nat → Prop
  | none => True
  | some k => k ≤ 2^53

theorem guarded (known : Layout q h n)
    (small : Safe q.bound) (ok : Tested q.log h q.bound a) :
    condition q.log h q.bound = some a := by
  cases eq : q.bound with
  | none =>
    rw [eq] at ok
    exact congrArg some (Eq.symm ok)
  | some k =>
    rw [eq] at ok small
    obtain ⟨saw,lt,rfl⟩ := ok
    rw [condition,ite_eq_left (Bool.and_eq_true_iff.mpr
      ⟨RegExpArray.ArrayFlow.saw_iff.mpr saw,decide_eq_true ⟨known.length_safe,small⟩⟩),lt]

theorem live_step (known : Layout q h n) (small : Safe q.bound) (ok : Step q h a t) :
    Layout q t (nextPos q n) ∧ Runs machine (stepPlan true q) h a t := by
  cases ok with
  | missing call =>
    obtain ⟨layout,_,_⟩ := missed known call
    exact ⟨layout,Flow.Runs.bind_iff.mpr ⟨.normal (.primitive .null),t,
      RegExpCursor.CursorFlow.request_iff.mpr call,.done⟩⟩
  | @matched i u _ _ call push test =>
    obtain ⟨after,_,_⟩ := matched known call
    obtain ⟨next,_,write⟩ := canonical_append after push
    refine ⟨next,Flow.Runs.bind_iff.mpr ⟨.normal (.object i),u,
      RegExpCursor.CursorFlow.request_iff.mpr call,?_⟩⟩
    change Runs machine (keepPlan true q i) u _ t
    rw [Flow.Linear.runs_iff,keep_effect,keep,write]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [guarded next small test]
    rfl

end JsProof.Test262.RegExpCollect.CollectionFlow
