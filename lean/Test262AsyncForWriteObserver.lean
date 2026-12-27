import Test262AsyncForWriteBody

/-!
The final promise callback observes the scope after leaving the consumer.
A mutable target, including a newly created sloppy global, is read back
from that state. A const binding keeps its lexical entry. Every successful
comparison leaves the heap, allocations and names unchanged.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Destructuring (State bind_normal_iff)
open Destructuring.Write (Observation)
open AsyncForBinding (asserted delivered)
open Async (bind_some)

def visible (s : State) (x : String) : Option Destructuring.Value :=
  match Destructuring.lookup x s.locals with
  | some v => v
  | none => Destructuring.global s x

def witnessed (s : State) (op : Observation) : Prop :=
  ∃ x v, op = .basic (.compare true (.read x) none (.const v)) ∧ visible s x = some v

theorem visible_origin {s t : State} {x : String} {v : Destructuring.Value}
    (h : (Destructuring.readName x).run s = some (.ok v,t)) :
    visible s x = some v ∧ t = s := by
  unfold Destructuring.readName at h
  obtain ⟨original,ready,read,h⟩ := bind_normal_iff.mp h
  have pair : ((Except.ok s : Except Destructuring.Error State),s) =
      (.ok original,ready) := Option.some.inj read
  have a := Except.ok.inj (congrArg Prod.fst pair)
  have b : s = ready := congrArg Prod.snd pair
  subst original ready
  unfold visible
  cases localSlot : Destructuring.lookup x s.locals <;> rw [localSlot] at h
  · cases seen : Destructuring.global s x <;> rw [seen] at h
    · dsimp only at h
      split at h <;> cases h
    · cases h
      exact ⟨rfl,rfl⟩
  · rename_i slot
    cases slot <;> cases h
    exact ⟨rfl,rfl⟩

theorem recorded {s t : State} {op : Observation}
    (ok : extra op = true)
    (h : (Destructuring.Write.observe false op).run s = some (.ok (),t)) :
    witnessed s op ∧ t = asserted s := by
  cases op with
  | basic test =>
    cases test with
    | compare same lhs k rhs =>
      cases same with
      | false => cases ok
      | true =>
        cases lhs with
        | const => cases ok
        | read x =>
          cases k with
          | some => cases ok
          | none =>
            cases rhs with
            | read => cases ok
            | const v =>
              rw [Destructuring.Write.observe,Destructuring.test,Destructuring.compare] at h
              obtain ⟨w,u,read,h⟩ := bind_normal_iff.mp h
              obtain ⟨seen,eq⟩ := visible_origin (x := x) read
              subst u
              change (Destructuring.checked (decide (w = v) == true)).run s = _ at h
              by_cases eq : w = v
              · subst v
                rw [decide_eq_true rfl] at h
                cases h
                exact ⟨⟨x,w,rfl,seen⟩,rfl⟩
              · rw [decide_eq_false eq] at h
                cases h
    | _ => cases ok
  | _ => cases ok

structure Retained (before final : State) (checks : List Observation) : Prop where
  observations : ∀ op ∈ checks, witnessed before op
  globals : final.globals = before.globals
  heap : final.heap = before.heap
  fresh : final.nextId = before.nextId
  locals : final.locals = before.locals
  count : final.checks = before.checks + checks.length
  history : final.history = List.replicate checks.length .asserted ++ before.history

theorem retains {s t : State} {xs : List Observation} (onlyReads : xs.all extra = true)
    (h : Destructuring.Sequence (Destructuring.Write.observe false) s xs t) :
    Retained s t xs := by
  induction h with
  | done =>
    exact ⟨(fun _ member => by cases member),rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @cons x s u xs t first _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at onlyReads
    obtain ⟨hit,rfl⟩ := recorded onlyReads.1 first
    have later := ih onlyReads.2
    refine ⟨?_,later.globals,later.heap,later.fresh,later.locals,?_,?_⟩
    · intro op member
      cases member with
      | head => exact hit
      | tail _ rest => exact later.observations _ rest
    · rw [later.count,List.length_cons,Nat.add_comm xs.length,← Nat.add_assoc]
      rfl
    · rw [later.history,List.length_cons,List.replicate_succ']
      rw [List.append_assoc]
      rfl

theorem expected_branch {obs : Observer} {d : State} {r : Exit} {result : Async.Outcome}
    {form c} (agrees : obs.listener.matches d r = true)
    (sent : delivered form c r result = true) :
    ((match obs.listener with | .rejects .. | .rejection .. => true | _ => false) != result.isRejection) = false := by
  cases what : obs.listener <;> rw [what] at agrees <;>
    cases r with
    | error => cases result <;> first | rfl | (cases agrees; done) | cases sent
    | ok u => cases u; cases result <;> first | rfl | (cases agrees; done) | cases sent

theorem seen_after {obs : Observer} {d before final : State} {r : Exit} {result : Async.Outcome}
    {form c} (agrees : obs.listener.matches d r = true)
    (sent : delivered form c r result = true)
    (h : observePost obs before result = some final) :
    Destructuring.Sequence (Destructuring.Write.observe false) before obs.checks final ∧
    Retained before final obs.checks := by
  unfold observePost at h
  dsimp only at h
  have agree := expected_branch agrees sent
  cases expected : obs.listener <;> rw [expected] at h agree <;> cases result <;> cases agree
  all_goals
    cases good : obs.checks.all extra <;> rw [good] at h
    · cases h
    obtain ⟨_,_,h⟩ := bind_some h
    obtain ⟨⟨v,t⟩,run,h⟩ := bind_some h
    cases v with
    | error => cases h
    | ok u =>
      cases u
      cases h
      have seq := Destructuring.sequence_iff.mp run
      exact ⟨seq,retains good seq⟩

end JsProof.Test262.AsyncForWrite
