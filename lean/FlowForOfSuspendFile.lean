import FlowForOfSuspendClient
import Test262ForOfSuspend

/-!
Each checked file finishes on the first done reply. The real VM store
after the calls equals that reply's snapshot, and further resumes keep
it fixed. The delegation count covers every inner and outer iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfSuspendComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Scalar Pull Cursor)
open ForOf.Suspend (Marks Place Event Control)
variable {p : Script} {s t : World} {out : Pull}
open ForOf.Suspend (Reply Client Request Probe)
variable {qs : List Request} {replies : List Reply}

open ForOf.Suspend (emit Valid expected)

def profile : ForOfComposition.Profile Client (List Reply) :=
  ⟨ForOf.Suspend.profile,evaluate,observe,evaluated,observed⟩

theorem terminal (s t : World) (earlier : List Reply) :
    after s (earlier ++ [(.done,t)]) = t := by
  induction earlier generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih x.2

theorem checked {strict source} (ok : ForOfComposition.Pass profile strict source) :
    ∃ ts c earlier last, LexedWith ForOf.lexAll strict source ts ∧
      ForOf.Suspend.read ts = some c ∧
      Trace (drive c.code c.requests.length) c.code.start (earlier ++ [(.done,last)]) last ∧
      Trace (observe c (earlier ++ [(.done,last)])) () () () ∧
      (∀ r ∈ earlier ++ [(.done,last)], Valid c.code r.2) ∧
      earlier.map Prod.fst = (emit c.code c.code.values).map Pull.item ∧
      last.status = .completed ∧ last.marks = expected c.code ∧
      Trace (resume c.code) last .done last ∧
      c.requests.length =
        (if c.code.star then c.code.values.length * c.code.values.length
         else c.code.values.length) + 1 := by
  obtain ⟨ts,c,out,lexed,read,hist,marked,⟨xs,last,rfl,emitted,done,m,stable⟩,count⟩ :=
    ForOf.Suspend.checked (ForOfComposition.pass_iff.mp ok)
  obtain ⟨calls,tests⟩ := history_iff.mpr ⟨hist,terminal _ _ _⟩
  refine ⟨ts,c,xs,last,lexed,read,calls,?_,marked,emitted,done,m,resume_iff.mpr stable,count⟩
  rw [Trace,Query.trace,observe,Query.require_iff,decide_eq_true_eq]
  refine ⟨?_,Query.trace.mp tests⟩
  cases h : c.code.star with
  | false => rw [ForOf.Suspend.direct c.code h,count,h];rfl
  | true => rw [ForOf.Suspend.delegated c.code h,count,h];rfl

end JsProof.Test262.ForOfSuspendComposition
