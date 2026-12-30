import ObjectRegExpReplaceScan
import ObjectAssignPlan

/-! An immediate miss of @@replace. The global branch performs
the strict positive-zero write before the first RegExpExec. A
non-global call enters RegExpExec with the original heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open RegExpQuery (strictWrite Written zero)
open RegExpExec (Ops Request Executes)

variable {S : Type} {ops : Ops S} {q : Request} {h t : Heap S}

def resetBefore (ops : Ops S) (q : Request) (h : Heap S) : Option (Heap S) := do
  if q.global then
    let (.normal _,u) ← strictWrite ops h q.receiver zero | none
    return u
  else some h

def Entered (ops : Ops S) (q : Request) (h u : Heap S) :=
  if q.global then Written ops h q.receiver zero (.normal (),u) else u = h

theorem entered (ok : resetBefore ops q h = some t) : Entered ops q h t := by
  unfold resetBefore at ok
  unfold Entered
  split <;> rename_i flag
  · rw [ite_eq_left flag] at ok
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next => cases rest; exact RegExpQuery.strict_iff.mp hit
    next => cases rest
  · rw [ite_eq_right flag] at ok
    exact (Option.some.inj ok).symm

def firstMiss (ops : Ops S) (q : Request) (h : Heap S) : Option (Heap S) := do
  let u ← resetBefore ops q h
  let (.normal none,t) ← RegExpExec.run ops u q.receiver q.subject | none
  return t

def Missed (ops : Ops S) (q : Request) (h t : Heap S) :=
  ∃ u, Entered ops q h u ∧ Executes ops u q.receiver q.subject (.normal none,t)

theorem missed (ok : firstMiss ops q h = some t) : Missed ops q h t := by
  unfold firstMiss at ok
  obtain ⟨u,hit,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,call,done⟩ := Assign.bind_some_iff.mp tail
  split at done
  next => cases done; exact ⟨u,entered hit,RegExpExec.run_iff.mp call⟩
  next => cases done

theorem Missed.scanned (r : Missed ops q h t) (fuel : Nat) :
    Scanned ops q (fuel+1) h (.normal [],t) := by
  obtain ⟨u,prior,call⟩ := r
  unfold Scanned
  unfold Entered at prior
  split at prior
  next yes =>
    rw [ite_eq_left yes]
    exact .normal prior (loop_iff.mp (miss call))
  next no =>
    rw [ite_eq_right no]
    subst u
    exact loop_iff.mp (miss call)

end JsProof.Objects.RegExpReplace
