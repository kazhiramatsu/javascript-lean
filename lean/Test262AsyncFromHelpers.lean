import Test262AsyncFromHelpersRead

/-!
The successful host call is $DONE() with zero arguments. The proof
requires exactly one such call after a normally fulfilled main promise.
The pinned helper's expected constructor is checked by realm identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Pass

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.sound ok⟩

theorem Pass.observed {strict : Bool} {effective : String}
    (h : Pass strict effective) :
    ∃ ts p s jobs, ∃ t : World, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      p.start = some s ∧ p.measure s = p.opening ∧ Reactions.Runs p.machine s jobs t ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.active = none ∧
      t.tasks.lookup 0 = some (.settled succeed) ∧ t.extra.reports = [none] ∧
      p.measure t = p.watch.expected ∧ t.extra.iterations = iterations p.scenario ∧
      t.extra.caught = caught p.scenario ∧ t.extra.probes = p.expected ∧
      (∀ o ∈ t.extra.probes, o.Good) ∧ t.extra.reactions = schedule p.scenario ∧
      t.requests = p.requests ∧ t.events = p.plan.flatMap AsyncFromSync.Step.events ∧
      t.results = p.plan.map AsyncFromSync.Step.result ∧
      (∀ more, p.machine.run s (jobs.length+more) = some t) := by
  obtain ⟨ts,p,lex,read,s,jobs,t,start,before,run,post,empty⟩ := h
  have a := post.observed
  exact ⟨ts,p,s,jobs,t,lex,read,start,before,run,empty,post.handled,post.idle,post.main,post.reports,
    post.measured,post.entries,post.trapped,a.trace,a.good,a.reactions,a.requests,a.ordered,
    a.settled,run.replay⟩

theorem Post.resumed {p s c arg} (h : Post p s) (e : p.scenario = .resumed c arg) :
    World.requests s = [first,⟨.raise,arg⟩,first] ∧
    s.extra.reactions = [.install .assertion,.firstAwait,.install .subject,
      .transfer .subject 0,.transfer .carrier 0,.check,.transfer .assertion 0,
      .after,.terminal,.report] ∧
    s.extra.probes = [.constructor (some c) c] ++ p.comparisons.map Comparison.goal ++
      [.done true,.terminal (.scalar .undef)] ∧
    replies p (.resumed c arg) (World.results s) = true := by
  rw [h.observed.requests,h.observed.reactions,h.observed.trace]
  have complete := h.observed.replies
  rw [e] at complete
  unfold Program.requests Program.expected
  rw [e]
  exact ⟨rfl,rfl,rfl,complete⟩

theorem Post.break_once {p s counted} (h : Post p s) (e : p.scenario = .loop (.exit counted)) :
    World.requests s = [first,exitLoop] ∧
    s.extra.reactions = [.next,.close,.report] ∧
    World.events s = (pull p.g.iter).events ++
      (AsyncFromSync.adapter p.g.iter exitLoop).events ∧
    argumentsLength first = 0 ∧ argumentsLength exitLoop = 0 := by
  rw [h.observed.requests,h.observed.reactions,h.observed.ordered]
  unfold Program.requests Program.plan
  rw [e]
  change _ ∧ _ ∧ (_ ++ (_ ++ [])) = _ ∧ _ ∧ _
  rw [List.append_nil]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Post.throw_getter {p s} (h : Post p s) (e : p.watch = .getter .raise) :
    (Watch.getter .raise).read (World.events s) = some 1 := by
  have measured := h.measured
  rw [Program.measure,e] at measured
  exact measured

end JsProof.Test262.AsyncFromHelpers
