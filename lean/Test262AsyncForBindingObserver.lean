import Test262AsyncForBindingInput

/-!
Every extra comparison in the rejection handler reads the post-state
outside the iteration's lexical environment. All writes, allocations and
object changes made before a throw remain visible to that handler.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Destructuring (State Test bind_normal_iff)
open Async (bind_some)

def witnessed (s : State) (op : Test) : Prop :=
  ∃ x n, op = .compare true (.read x) none (.const (.num n)) ∧
    Destructuring.global s x = some (.num n)

def asserted (s : State) := { s.push .asserted with checks := s.checks+1 }

theorem read_global {s t : State} {x : String} {v : Destructuring.Value}
    (left : s.locals = []) (h : (Destructuring.readName x).run s = some (.ok v,t)) :
    Destructuring.global s x = some v ∧ t = s := by
  unfold Destructuring.readName at h
  obtain ⟨original,ready,read,h⟩ := bind_normal_iff.mp h
  have pair : ((Except.ok s : Except Destructuring.Error State),s) =
      (.ok original,ready) := Option.some.inj read
  have a := Except.ok.inj (congrArg Prod.fst pair)
  have b : s = ready := congrArg Prod.snd pair
  subst original ready
  rw [left,Destructuring.lookup] at h
  cases seen : Destructuring.global s x with
  | none =>
    rw [seen] at h
    dsimp only at h
    split at h <;> cases h
  | some w =>
    rw [seen] at h
    cases h
    exact ⟨rfl,rfl⟩

theorem compared {s t : State} {x : String} {n : Nat}
    (left : s.locals = [])
    (h : (Destructuring.test false (.compare true (.read x) none (.const (.num n)))).run s =
      some (.ok (),t)) :
    Destructuring.global s x = some (.num n) ∧ t = asserted s := by
  rw [Destructuring.test,Destructuring.compare] at h
  obtain ⟨v,u,read,h⟩ := bind_normal_iff.mp h
  obtain ⟨seen,eq⟩ := read_global (x := x) left read
  subst u
  change (Destructuring.checked (decide (v = Destructuring.Value.num n) == true)).run s = _ at h
  by_cases actual : v = Destructuring.Value.num n
  · subst v
    rw [decide_eq_true rfl] at h
    cases h
    exact ⟨seen,rfl⟩
  · rw [decide_eq_false actual] at h
    cases h

theorem recorded {s t : State} {op : Test} (left : s.locals = []) (onlyRead : compareGlobal op = true)
    (h : (Destructuring.test false op).run s = some (.ok (),t)) :
    witnessed s op ∧ t = asserted s := by
  cases op with
  | compare same lhs key rhs =>
    cases same with
    | false => cases onlyRead
    | true =>
      cases lhs with
      | const => cases onlyRead
      | read x =>
        cases key with
        | some => cases onlyRead
        | none =>
          cases rhs with
          | read => cases onlyRead
          | const v =>
            cases v with
            | num n =>
              obtain ⟨seen,out⟩ := compared left h
              exact ⟨⟨x,n,rfl,seen⟩,out⟩
            | _ => cases onlyRead
  | _ => cases onlyRead

structure Retained (before final : State) (xs : List Test) : Prop where
  observations : ∀ op ∈ xs, witnessed before op
  globals : final.globals = before.globals
  heap : final.heap = before.heap
  fresh : final.nextId = before.nextId
  locals : final.locals = []
  checks : final.checks = before.checks + xs.length
  history : final.history = List.replicate xs.length .asserted ++ before.history

theorem retains {s t : State} {xs : List Test} (left : s.locals = [])
    (onlyReads : xs.all compareGlobal = true)
    (h : Destructuring.Sequence (Destructuring.test false) s xs t) :
    Retained s t xs := by
  induction h with
  | done =>
    exact ⟨(fun _ member => by cases member),rfl,rfl,rfl,left,rfl,rfl⟩
  | @cons x s u xs t first _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at onlyReads
    obtain ⟨hit,rfl⟩ := recorded left onlyReads.1 first
    have later := ih left onlyReads.2
    refine ⟨?_,later.globals,later.heap,later.fresh,later.locals,?_,?_⟩
    · intro op member
      cases member with
      | head => exact hit
      | tail _ rest => exact later.observations _ rest
    · rw [later.checks,List.length_cons,Nat.add_comm xs.length,← Nat.add_assoc]
      rfl
    · rw [later.history,List.length_cons,List.replicate_succ']
      rw [List.append_assoc]
      rfl

theorem seen_after {p : Program} {r : Exit} {d final : State} (accepted : matchesExit p r d = true)
    (h : after p r d = some final) :
    Destructuring.Sequence (Destructuring.test false) (outside d) p.after final ∧
    Retained d final p.after := by
  unfold after at h
  rw [accepted] at h
  cases onlyReads : p.after.all compareGlobal <;> rw [onlyReads] at h
  · cases h
  · obtain ⟨_,_,h⟩ := bind_some h
    obtain ⟨⟨v,t⟩,run,h⟩ := bind_some h
    cases v with
    | error => cases h
    | ok u =>
      cases u
      cases h
      have seq := Destructuring.sequence_iff.mp run
      have receipt := retains rfl onlyReads seq
      exact ⟨seq,receipt.observations,receipt.globals,receipt.heap,receipt.fresh,
        receipt.locals,receipt.checks,receipt.history⟩

end JsProof.Test262.AsyncForBinding
