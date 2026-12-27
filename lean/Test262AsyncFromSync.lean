import Test262AsyncFromSyncRead

/-!
Bind the complete script to the common adapter and client proof.
The async-mode bit is checked independently of the source proposal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
def Pass (asyncFlag strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.asynchronous = asyncFlag ∧ p.Pass

theorem pass {src header body : String} {ts : Tokens} {p : Program} {asyncFlag : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : checkFor asyncFlag p = true) (strict : Bool) :
    Pass asyncFlag strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,mode ok⟩

theorem Pass.observed {asyncFlag strict : Bool} {effective : String}
    (h : Pass asyncFlag strict effective) :
    ∃ ts p s jobs, ∃ t : World, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      p.start = some s ∧ Reactions.Runs p.machine s jobs t ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.active = none ∧
      t.extra.reports = (if asyncFlag then [.scalar .undef] else []) ∧
      t.extra.checks = p.expected ∧ (∀ o ∈ t.extra.checks, o.good) ∧
      t.extra.reactions = p.reactions ∧ t.requests = p.requests ∧
      t.events = p.steps.flatMap Step.events ∧ t.results = p.steps.map Step.result ∧
      (∀ more, p.machine.run s (jobs.length+more) = some t) := by
  obtain ⟨ts,p,lex,read,rfl,s,jobs,t,started,run,post,empty⟩ := h
  exact ⟨ts,p,s,jobs,t,lex,read,started,run,empty,post.handled,post.idle,post.notices,
    post.trace,post.good,post.reactions,post.requests,post.ordered,post.settled,run.replay⟩

theorem Post.nested {p s q test} (post : Post p s) (h : p.use = .nested q test) :
    s.phase = .completed ∧ s.requests = [next,q,next] ∧
      (∃ v r, s.results = [.item v false,r,.item .undef true] ∧ test.reply r = true) ∧
      s.extra.reports = [.scalar .undef] ∧
      s.extra.checks = test.expected ++ (Expect.completed .undef).expected ∧
      s.extra.reactions = [.openNested q test,.rescue,.compare test true,
        .compare (.completed .undef) false,.rescue,.notify] := by
  have done := post.replies
  rw [h] at done
  rw [post.phase,post.requests,post.notices,post.trace,post.reactions]
  unfold Program.expectedPhase Program.requests Program.reports Program.asynchronous
    Program.expected Program.reactions
  rw [h]
  exact ⟨rfl,rfl,nested_replies done,rfl,rfl,rfl⟩

theorem separated (p : Program) (h : checkFor true p = true) :
    checkFor false p = false := by
  rw [checkFor,(mode h).1]
  rfl

end JsProof.Test262.AsyncFromSync
