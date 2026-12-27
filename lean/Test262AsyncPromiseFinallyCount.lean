import Test262AsyncPromiseFinallyEffects

/-!
The assertion constant is arbitrary. Seven calls arise from one seed, three public registrations, immediate cleanup resolution, the restoring child and the ignored result of adoption. The observer has not run at this cut.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (Pair Job Tag)

def watcher (cap : Pair) (r : Async.Outcome) : Job :=
  (.reaction cap (.thenPair .absent .absent),r)

def birthTrace (f : File) : List Cause :=
  [f.origin,.chain,.chain,.chain,.cleanup,.restore,.adoption]

structure Counted (f : File) (s : State) : Prop where
  count : s.count = 7
  ids : s.allocations.map Birth.id = [0,1,2,3,4,5,6]
  causes : s.allocations.map Birth.cause = birthTrace f
  constructors : s.allocations.map Birth.family =
    [.counted,.counted,.counted,.counted,.counted,.counted,.counted]
  sources : s.calls.map Call.source = [0,1,2,4,5]
  unobserved : s.observed = []
  settled : s.world.tasks.lookup 1 = some (.settled f.expected)
  queue : s.world.tasks.queue = [watcher ⟨2,2⟩ f.expected]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem seven (seed : Seed) (expected : Nat) :
    let f := File.count seed expected
    ∃ s, f.pause 4 = some s ∧ Counted f s := by
  cases seed <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem count_observation {seed : Seed} {expected : Nat} {last : State}
    (run : (File.count seed expected).Execution last) :
    let f := File.count seed expected
    ∃ s first before after, f.pause 4 = some s ∧ Counted f s ∧
      f.launch = some first ∧ before.length = 4 ∧
      Reactions.Runs f.engine first (before ++ watcher ⟨2,2⟩ f.expected :: after) last ∧
      Reactions.Runs f.engine s (watcher ⟨2,2⟩ f.expected :: after) last := by
  obtain ⟨s,cut,facts⟩ := seven seed expected
  obtain ⟨first,before,after,launch,len,steps,rest⟩ := run.boundary cut facts.queue
  exact ⟨s,first,before,after,cut,facts,launch,len,steps,rest⟩

end JsProof.Test262.AsyncPromiseFinally
