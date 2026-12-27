import Test262AsyncPromiseFinallyCount

/-!
For all payload numerals and observer assertions the reused receiver is visited once. A rejected cleanup replaces the outward reason, but calling the retained thrower still throws the original object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome)
open PromiseMethod (Pair Job Tag)

structure Reused (f : File) (s : State) : Prop where
  ids : s.allocations.map Birth.id = [0,1,2,3,4,5,6]
  causes : s.allocations.map Birth.cause =
    [f.origin,f.origin,.chain,.chain,.chain,.restore,.adoption]
  constructors : s.allocations.map Birth.family =
    [.subclass,.subclass,.subclass,.subclass,.subclass,.subclass,.subclass]
  sources : s.publicCalls.map Call.source = [0,2,3,1,5]
  calls : s.publicCalls.length = 5
  unique : s.on 1 = [⟨1,.recover f.initial,⟨5,5⟩,true,2⟩]
  unobserved : s.observed = []
  settled : s.world.tasks.lookup 2 = some (.settled f.expected)
  queue : s.world.tasks.queue = [watcher ⟨3,3⟩ f.expected]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem five (reject : Bool) (n total hits index : Nat) :
    let f := File.reuse reject n total hits index
    ∃ s, f.pause 4 = some s ∧ Reused f s := by
  cases reject <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Reused.closure {f : File} {s : State} (h : Reused f s) :
    ∃ c, s.on 1 = [c] ∧ c.get true = none ∧ c.route.arguments.length = 1 ∧
      c.forwarded = 2 ∧ (c.get false).bind Generated.invoke = some f.initial :=
  ⟨_,h.unique,rfl,rfl,rfl,rfl⟩

theorem saved_thrower {n total hits index : Nat} {s : State}
    (h : Reused (.reuse true n total hits index) s) :
    (∃ c, s.on 1 = [c] ∧
      (c.get false).bind Generated.invoke = some (.rejected original)) ∧
    s.world.tasks.lookup 2 = some (.settled (.rejected (PromiseMethod.number n))) := by
  obtain ⟨c,found,_,_,_,saved⟩ := h.closure
  exact ⟨⟨c,found,saved⟩,h.settled⟩

theorem saved_value {n total hits index : Nat} {s : State}
    (h : Reused (.reuse false n total hits index) s) :
    (∃ c, s.on 1 = [c] ∧
      (c.get false).bind Generated.invoke = some (.fulfilled original)) ∧
    s.world.tasks.lookup 2 = some (.settled (.fulfilled original)) := by
  obtain ⟨c,found,_,_,_,saved⟩ := h.closure
  exact ⟨⟨c,found,saved⟩,h.settled⟩

theorem reuse_observation {reject : Bool} {n total hits index : Nat} {last : State}
    (run : (File.reuse reject n total hits index).Execution last) :
    let f := File.reuse reject n total hits index
    ∃ s first before after, f.pause 4 = some s ∧ Reused f s ∧
      f.launch = some first ∧ before.length = 4 ∧
      Reactions.Runs f.engine first (before ++ watcher ⟨3,3⟩ f.expected :: after) last ∧
      Reactions.Runs f.engine s (watcher ⟨3,3⟩ f.expected :: after) last := by
  obtain ⟨s,cut,facts⟩ := five reject n total hits index
  obtain ⟨first,before,after,launch,len,steps,rest⟩ := run.boundary cut facts.queue
  exact ⟨s,first,before,after,cut,facts,launch,len,steps,rest⟩

end JsProof.Test262.AsyncPromiseFinally
