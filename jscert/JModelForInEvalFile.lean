import JModelForInEvalTape

/-!
The outer reader checks a literal eval argument whose decoding is
recovered from the successful parse. A nonempty traversal determines
the last binding and the normal completion. Scope replay preserves
the distinction between caller cells and eval-local declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInEvalFile
open Test262 Test262.ForInEval
open ForInEvalTape (replayKeys searches)
open AsyncMachine (Ends)

def Evidence (strict : Bool) (p : ForInEval.Program) :=
  ∃ h r ctx, p.rhs.heap = some h ∧
    ForInCarry.Reached (ForInVisit.action 0 false) [] 12 .undef h (Objects.ForIn.start 0) r ∧
    r.keys ≠ [] ∧ Ends (replayKeys r.keys) (initial strict p.declares) () ctx ∧
    ctx.read = r.heap.extra.index ∧ ctx.outer = survives strict p.declares r.heap.extra.index ∧
    Ends (searches p.rhs.join p.queries) r.heap.extra.output (true,p.queries) r.heap.extra.output

theorem observed {strict : Bool} {p : ForInEval.Program} :
    Evidence strict p ↔ Observed strict p := by
  constructor
  · rintro ⟨h,r,ctx,init,ran,ne,loop,read,outer,queries⟩
    obtain ⟨n,le,w⟩ := (ForInCarry.trace_iff (ForInVisit.models _ _)).mp ran
    obtain ⟨_,unique,exit,_⟩ := nonempty w ne
    cases ForInEvalTape.replay.mp loop
    have all := ForInEvalTape.queries.mp queries
    exact ⟨r,⟨h,n,init,le,w⟩,ne,unique,exit,read,outer,all_calls (success.mpr all),all⟩
  · rintro ⟨r,⟨h,n,init,le,w⟩,ne,_,_,read,outer,_,all⟩
    exact ⟨h,r,_,init,(ForInCarry.trace_iff (ForInVisit.models _ _)).mpr ⟨n,le,w⟩,
      ne,ForInEvalTape.replay.mpr rfl,read,outer,ForInEvalTape.queries.mpr all⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    ForInEval.Pass strict src ↔
      Accepted sys s ForInEval.lex ForInEval.parse strict src (Evidence strict) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,_,d⟩ => ⟨ts,p,h,r,observed.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,decoded r,observed.mp d⟩⟩

end JsProof.JSCert.Registered.ForInEvalFile
