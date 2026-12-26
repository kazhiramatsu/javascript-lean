import Test262Properties

/-! Consequences for any successful source certificate. The helper has
one final heap for a given input, even when its first write fails. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Properties
open Objects

variable {S : Type} {call : Calls S} {before a b : Heap S} {i : ObjectId}
  {k : Key} {old trial : Objects.Value} {w : Bool}

theorem WriteProbe.deterministic
    (left : WriteProbe call before i k old trial w a)
    (right : WriteProbe call before i k old trial w b) : a = b := by
  obtain ⟨x,_,setX,_,_,revertX⟩ := left
  obtain ⟨y,_,setY,_,_,revertY⟩ := right
  have changed := (Prod.mk.inj (setX.deterministic setY)).2
  subst y
  rcases revertX with ⟨yes,restoreX⟩ | ⟨no,rfl⟩
  · rcases revertY with ⟨_,restoreY⟩ | ⟨no,_⟩
    · exact (Prod.mk.inj (restoreX.deterministic restoreY)).2
    · cases yes.symm.trans no
  · rcases revertY with ⟨yes,_⟩ | ⟨_,eq⟩
    · cases yes.symm.trans no
    · exact eq.symm

theorem Probed.deterministic
    (left : Probed call before i k old trial w a)
    (right : Probed call before i k old trial w b) : a = b := by
  obtain ⟨_,x,_,_,_,_,_,_,testX,_,_,deleteX,_⟩ := left
  obtain ⟨_,y,_,_,_,_,_,_,testY,_,_,deleteY,_⟩ := right
  have ready := testX.deterministic testY
  subst y
  exact (Prod.mk.inj (Option.some.inj (deleteX.symm.trans deleteY))).2

theorem Probed.absent (run : Probed call before i k old trial w a) :
    ∃ o, a.node i = some o ∧ o.own k = none := by
  obtain ⟨_,_,_,last,_,_,_,_,_,_,_,_,after,missing⟩ := run
  exact ⟨last,after,missing⟩

def UniqueOutcome (s : Statement) (p : Site) : Prop :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (i fn : ObjectId) (o : Object),
    h.node i = some o → o.own s.key = some (p.descriptor fn) →
    ∃ after, Probed call h i s.key (p.original fn) p.trial p.writable after ∧
      (∃ final, after.node i = some final ∧ final.own s.key = none) ∧
      ∀ other, Probed call h i s.key (p.original fn) p.trial p.writable other → other = after

theorem Executes.outcome {s : Statement} {p : Site} (run : Executes s p) : UniqueOutcome s p := by
  intro S call h i fn o node own
  obtain ⟨after,step⟩ := run S call h i fn o node own
  exact ⟨after,step,step.absent,fun _ other => other.deterministic step⟩

-- Reuse an existing source certificate without evaluating the parser again.
theorem Pass.outcome {table : Table} {strict : Bool} {source : String}
    (proved : Pass table strict source) :
    ∃ ts s p, Lexed strict source ts ∧ parse ts = some [s] ∧
      lookup table s = some p ∧ p.entry ∈ table ∧ p.entry.locate s = some p.field ∧
      Matches s p ∧ UniqueOutcome s p := by
  obtain ⟨ts,_,lexed,parsed,_,done⟩ := proved
  cases done with
  | single ok =>
    obtain ⟨p,bound,mem,slot,_,_,values,run⟩ := ok
    exact ⟨ts,_,p,lexed,parsed,bound,mem,slot,values,run.outcome⟩

end JsProof.Test262.Properties
