import FlowClassCollectorCursor

/-! Classify match and miss and preserve all previously allocated data through materialization. -/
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

def nextPos (q : Loop) (n : Nat) :=
  if q.receiver.code.stateful then RegExpCore.last (answerAt q n) else n

theorem hit_bound (q : Loop) (n : Nat) : RegExpCore.last (answerAt q n) ≤ q.input.length :=
  RegExpCore.bounded (RegExpCore.seek_iff.mp rfl)

theorem after_materialize {answer : RegExpCore.AnswerId} {result : RegExpCore.Result}
    (known : Layout q h n)
    (made : RegExpCore.Materialized 1 q.input q.receiver.code.captures h result
      (.normal answer,t)) :
    Layout q t n ∧ cursor t = cursor h ∧ answer.isSome = result.isSome := by
  cases made with
  | absent => exact ⟨known,rfl,rfl⟩
  | @found r _ _ alloc _ _ _ =>
    have keep := known.allocate (RegExpCore.array 1 q.input q.receiver.code.captures r)
    have count : cursor (h.allocate (RegExpCore.array 1 q.input q.receiver.code.captures r)).2 =
        cursor h := rfl
    rw [alloc] at keep count
    exact ⟨keep,count,rfl⟩

theorem commit_frame {answer : RegExpCore.AnswerId}
    (known : Layout q h n)
    (done : RegExpCore.Committed ops q.receiver.code q.input q.receiver.id (answerAt q n)
      h (.normal answer,t)) :
    Layout q t (nextPos q n) ∧ cursor t = cursor h ∧ answer.isSome = (answerAt q n).isSome := by
  rw [RegExpCore.Committed] at done
  rw [nextPos]
  by_cases active : q.receiver.code.stateful = true
  · rw [ite_eq_left active] at done ⊢
    obtain ⟨u,write,layout,count⟩ := known.rewrite (hit_bound q n)
    cases done with
    | normal store made =>
      cases write.symm.trans (set_iff.mp store)
      obtain ⟨next,cursorEq,present⟩ := after_materialize layout made
      exact ⟨next,cursorEq.trans count,present⟩
  rw [ite_eq_right active] at done ⊢
  exact after_materialize known done

end JsProof.Test262.RegExpCollect.CollectionFlow
