import Test262TypedRABAttemptSchedule

/-!
Read the invocation indices back from the event list. Every successful
step in this fragment has a call. In particular the first call in either
traversal must execute the guarded resize, and no later one can repeat it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)
open IteratorAttempt (tracking freshBlock Clear Physical phase indexArg)
open IteratorResizeCallback (concrete)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayIndex (converted exactCell Filled)
open TypedSpeciesDefault (fresh fresh_length)
open IteratorAttempt (Ready)
open TypedRABCallback (Creates creates validated)

open ArrayCallback (Loop Progress Event)
variable {q : Frame} {h t : Memory} {z : Trail State} {s : Progress} {k pos : Nat}
    {x v : V}

theorem sink_preserves {out} (ok : (machine q).loop.store h k v s = some out) :
    out.2.extra.indices = h.extra.indices := by
  obtain ⟨_,_,used⟩ := unpack ok
  obtain ⟨_,step,rfl⟩ := Assign.map_some used
  obtain ⟨_,_,_,eq⟩ := recorded step
  rw [eq]
  rfl

theorem answer_preserves {out} (ok : (machine q).loop.result h s k x v = some out) :
    out.2.extra.indices = h.extra.indices := by
  rw [Loop.result] at ok
  split at ok <;> first
    | exact sink_preserves ok
    | (cases ok;rfl)
    | (split at ok <;> first | exact sink_preserves ok | (cases ok;rfl))

theorem present {out} (ok : (machine q).loop.present h s k x = some out) :
    out.2.extra.indices = (q.observation ((machine q).event s k x)).toList ++
      h.extra.indices := by
  change _ = (((machine q).loop.callFor s k x).bind fun fn =>
    indexArg q.method.folds fn.args).toList ++ h.extra.indices
  rw [Loop.present] at ok
  cases plan : (machine q).loop.callFor s k x with
  | none => rw [plan] at ok;cases ok;rfl
  | some fn =>
    rw [plan] at ok
    obtain ⟨⟨ans,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨i,_,read,reply,next,_⟩ := invoked (q:=q) hit
    subst ans
    change (machine q).loop.result _ s k x _ = _ at rest
    dsimp only [Option.bind]
    rw [read,answer_preserves rest,next]
    rfl

theorem trace (path : Traversal (machine q) h s pos z) :
    z.heap.extra.indices.reverse = h.extra.indices.reverse ++ z.events.filterMap q.observation := by
  induction path with
  | done => exact (List.append_nil _).symm
  | stop _ _ done _ =>
    have update := present done
    dsimp only
    rw [update,List.reverse_append,List.filterMap_cons]
    split <;> rename_i eq <;> rw [eq] <;> rfl
  | more _ _ done _ _ ih =>
    have update := present done
    dsimp only [ArrayCallback.Trail.prepend]
    rw [ih,update,List.reverse_append,List.append_assoc,List.filterMap_cons]
    split <;> rename_i eq <;> rw [eq] <;> rfl

theorem count (q : Frame) (events : List Event) :
    (events.filterMap q.observation).length ≤ events.length := by
  induction events with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filterMap_cons,List.length_cons]
    cases which : q.observation x with
    | none => exact Nat.le.step ih
    | some d => exact Nat.succ_le_succ ih

theorem all_present {events : List Event}
    (complete : (events.filterMap q.observation).length = events.length) :
    ∀ ev ∈ events, ∃ fn, ev.call = some fn := by
  induction events with
  | nil => intro _ bad;cases bad
  | cons ev events ih =>
    rw [List.filterMap_cons,List.length_cons] at complete
    cases call : ev.call with
    | none =>
      have none : q.observation ev = Option.none := by rw [Frame.observation,call];rfl
      rw [none] at complete
      exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq complete.symm)
        (count q events)))
    | some fn =>
      cases obs : q.observation ev with
      | none =>
        rw [obs] at complete
        exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq complete.symm)
          (count q events)))
      | some i =>
        rw [obs] at complete
        intro event mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact ⟨fn,call⟩
        · exact ih (Nat.succ.inj complete) event rest

theorem invoked_all {other shrunk env} (limit : q.size ≤ 3) (steps : Verified q other shrunk env z) :
    z.heap.extra.indices.reverse = z.events.filterMap q.observation ∧
    z.events ≠ [] ∧ ∀ ev ∈ z.events, ∃ fn, ev.call = some fn := by
  have seen : z.heap.extra.indices.reverse = z.events.filterMap q.observation :=
    trace (checked limit steps.path).1
  refine ⟨seen,?_,all_present (q:=q) ?_⟩
  · intro no
    have less := steps.attempted
    rw [steps.visitedAll.1,← steps.visitedAll.2,no] at less
    cases less
  · rw [← seen,List.length_reverse,steps.visitedAll.1,steps.visitedAll.2]
end JsProof.Test262.TypedRABAttempt
