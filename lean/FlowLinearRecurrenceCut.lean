import FlowLinearRecurrence

/-!
Cut a recursive computation at an arbitrary completed head. The prefix
contains exactly that many head operations, and the suffix resumes with
the decision and store produced there. A terminal decision admits no
positive-length prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.LinearRecurrence
open Flow.Linear (Code effect)
open Flow (Runs)
variable {S A I O : Type}
variable {step : Step S I O} {init : Code S (Decision O I)}
  {s t u : S} {q r : Decision O I} {i : I} {m n : Nat} {out : O}


def prefixCode (step : Step S I O) : Nat → Decision O I → Code S (Decision O I)
  | 0,q => .done q
  | _+1,.inl _ => .blocked "head requested after termination"
  | n+1,.inr i => (step i).bind (prefixCode step n)

abbrev Prefix (step : Step S I O) (q : Decision O I) (s : S)
    (n : Nat) (r : Decision O I) (t : S) :=
  VM.Trace Linear.expansion (VM.start (prefixCode step n q) s) (VM.start (.done r) t)

theorem zero : Prefix step q s 0 r t ↔ q = r ∧ s = t := by
  rw [Prefix,VM.execution_iff,prefixCode,Runs.done_iff]

theorem positive : Prefix step q s (n+1) r t ↔
    ∃ i next u, q = .inr i ∧ effect (step i) s = some (next,u) ∧
      Prefix step next u n r t := by
  cases q with
  | inl o =>
    rw [Prefix,VM.execution_iff,prefixCode]
    constructor
    · intro h; cases h
    · rintro ⟨_,_,_,bad,_⟩; cases bad
  | inr i =>
    rw [Prefix,VM.execution_iff,prefixCode,Runs.bind_iff]
    constructor
    · rintro ⟨q,u,one,tail⟩
      exact ⟨i,q,u,rfl,Linear.runs_iff.mp one,VM.execution_iff.mpr tail⟩
    · rintro ⟨i,q,u,eq,one,tail⟩
      cases eq
      exact ⟨q,u,Linear.runs_iff.mpr one,VM.execution_iff.mp tail⟩

theorem append : Prefix step q s (m+n) r t ↔
    ∃ middle u, Prefix step q s m middle u ∧ Prefix step middle u n r t := by
  induction m generalizing q s with
  | zero =>
    rw [Nat.zero_add]
    constructor
    · exact fun h => ⟨_,_,zero.mpr ⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,left,right⟩
      obtain ⟨rfl,rfl⟩ := zero.mp left
      exact right
  | succ m ih =>
    rw [Nat.succ_add,positive]
    constructor
    · rintro ⟨i,next,v,rfl,hit,tail⟩
      obtain ⟨mid,u,a,b⟩ := ih.mp tail
      exact ⟨mid,u,positive.mpr ⟨i,next,v,rfl,hit,a⟩,b⟩
    · rintro ⟨mid,u,left,right⟩
      obtain ⟨i,next,v,rfl,hit,tail⟩ := positive.mp left
      exact ⟨i,next,v,rfl,hit,ih.mpr ⟨mid,u,tail,right⟩⟩

theorem finished : Prefix step q s n (.inl out) t ↔ Path step q s n out t := by
  induction n generalizing q s with
  | zero =>
    rw [zero]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [positive]
    constructor
    · rintro ⟨i,next,u,rfl,hit,tail⟩
      exact .next hit (ih.mp tail)
    · intro h
      cases h with
      | next hit tail => exact ⟨_,_,_,rfl,hit,ih.mpr tail⟩

theorem cut : Trace step (resume q) s (m+n) out t ↔
    ∃ middle u, Prefix step q s m middle u ∧ Trace step (resume middle) u n out t := by
  rw [resume_iff,← finished,append]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (finished.trans resume_iff.symm)

theorem start_linear :
    Trace step (start init) s n out t ↔
      VM.Trace Linear.expansion (VM.start (init.bind (prefixCode step n)) s)
        (VM.start (.done (.inl out)) t) := by
  rw [start_iff,VM.execution_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Linear.runs_iff.symm (finished.symm.trans VM.execution_iff)

end JsProof.Flow.LinearRecurrence
