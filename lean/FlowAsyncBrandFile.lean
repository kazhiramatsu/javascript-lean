import FlowAsyncBrandReaction
import FlowAsyncEdgeFile
import FlowAsyncEdgePrefix

/-!
A receiver mismatch schedules a rejection without throwing from the
method call. Inspectors run only after all those promises have settled.
Their error identities remain distinct in the final store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncBrandComposition
open AsyncGeneratorBrand
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Trace (p : Client) := (implementation p).Trace
abbrev Prefix (p : Client) := (implementation p).Prefix

variable {p : Client} {s t u : World} {js : List Job} {n : Nat}

theorem trace_iff : Trace p s js t ↔ Evidence p s js t := by
  constructor
  · intro run
    have e := (implementation p).trace_iff.mp run
    have done := completed e
    exact ⟨e,p.registered,done,done.once,e.queue,⟨e.steps.empty,e.accepted.2⟩,
      first_wave e,done.cost.trans p.count,e.replay,fun _ _ _ eq => called e eq⟩
  · exact fun h => (implementation p).trace_iff.mpr h.execution

theorem ready (before after : List Call) (c : Call) (atCall : p.calls = before ++ c :: after)
    (cut : Prefix p 0 s) :
    (∃ rest, s.tasks.queue = tests 0 p.calls ++ rest) ∧
    request before.length < s.tasks.fresh ∧
    s.tasks.lookup (request before.length) = some (.settled (fault before.length)) := by
  obtain ⟨_,start,h⟩ := (implementation p).prefix_iff.mp cut
  cases LinearJobs.prefix_zero.mp h
  exact ⟨starts start,initial_rejections start atCall⟩

theorem wrong (before after : List Call) (c : Call) (atCall : p.calls = before ++ c :: after)
    (ctor : c.expected = .range) : ¬ (implementation p).Passes :=
  fun run => wrong_constructor atCall ctor ((implementation p).passes_iff.mp run)

theorem history (cut : Prefix p n u) (run : Trace p s js t) :
    u.data.jobs = js.take n := by
  apply cut.history run (fun jobs state => state.jobs = jobs)
  · intro x ops start
    cases start
    rfl
  · intro prior f x j y ops step known
    change p.advance f x j = some (y,ops) at step
    cases reaction_iff.mp step
    exact congrArg (· ++ [j]) known

abbrev Pass := AsyncEdgeComposition.File AsyncGeneratorBrand.lexAll
  AsyncGeneratorBrand.parse AsyncGeneratorBrand.Program.driver implementation
variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncGeneratorBrand.Pass strict effective :=
  AsyncEdgeComposition.file_iff

theorem interpreted_iff :
    Pass strict effective ↔ AsyncGeneratorBrand.Interpreted strict effective :=
  AsyncEdgeComposition.semantics_iff rules AsyncGeneratorBrand.implements

theorem pass {header body source : String} {ts : AsyncGeneratorBrand.Tokens} {p : Client}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncGeneratorBrand.lexAll body = .ok ts)
    (read : AsyncGeneratorBrand.parse ts = some p) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict source) :=
  pass_iff.mpr (AsyncGeneratorBrand.pass bind comment tokens read ok strict)

theorem Pass.evidence (h : Pass strict effective) :
    ∃ ts p s jobs t, LexedWith AsyncGeneratorBrand.lexAll strict effective ts ∧
      AsyncGeneratorBrand.parse ts = some p ∧ Trace p s jobs t ∧ Evidence p s jobs t ∧
      PromiseSpec.Conforms (PromiseSpec.callbacks p.driver) jobs ∧
      PromiseSpec.Conforms (rules p) jobs := by
  obtain ⟨ts,p,tokens,read,s,jobs,t,run⟩ := h
  exact ⟨ts,p,s,jobs,t,tokens,read,run,trace_iff.mp run,run.both (AsyncGeneratorBrand.implements p)⟩

end JsProof.Test262.AsyncBrandComposition
