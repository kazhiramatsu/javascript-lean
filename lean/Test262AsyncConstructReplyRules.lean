import Test262AsyncConstructStartRules

/-!
Completion of the first native await discharges exactly two
requests. Reply fields and the promise result identity must agree
before the handler can perform a comparison.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncConstruct
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

def answer : Outcome → Response
  | .fulfilled v => .item v false
  | .rejected e => .reject e

inductive Yield (a : Actor) (r : Outcome) : Actor → List Op → Prop
  | both {x y} : a.queue.pending = [x,y] →
      Yield a r {a with queue := (a.queue.reply x (answer r) [y]).close}
        [.settle x ((answer r).result x),.settle y (.fulfilled (.object (2*y+2)))]

theorem yield_iff {a r t ops} : yieldValue a r = some (t,ops) ↔ Yield a r t ops := by
  constructor
  · intro h
    rw [yieldValue] at h
    cases ids : a.queue.pending with
    | nil => rw [ids] at h; cases h
    | cons x rest =>
      cases rest with
      | nil => rw [ids] at h; cases h
      | cons y more =>
        cases more with
        | nil =>
          rw [ids] at h
          cases r <;> cases h <;> exact .both ids
        | cons => rw [ids] at h; cases h
  · rintro ⟨ids⟩
    rw [yieldValue,ids]
    cases r <;> rfl

theorem both_delivered {a r t ops} (step : Yield a r t ops) :
    ∃ x y, a.queue.pending = [x,y] ∧ t.queue.pending = [] ∧
      t.queue.delivered = a.queue.delivered ++ [(x,answer r),(y,ended)] := by
  cases step with
  | both ids =>
    refine ⟨_,_,ids,rfl,?_⟩
    change (a.queue.delivered ++ [_]) ++ [_] = _
    rw [List.append_assoc]
    rfl

inductive Delivered (a : Actor) (id : Nat) : Outcome → Response → Prop
  | reply {r} : a.queue.find id = some r → Delivered a id (r.result id) r

theorem deliver_iff {a id out r} : deliver a id out = some r ↔ Delivered a id out r := by
  constructor
  · intro h
    unfold deliver at h
    obtain ⟨_,found,h⟩ := AsyncEdge.bind_some h
    obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some h
    cases h
    rw [AsyncEdge.guard_true eq]
    exact .reply found
  · rintro ⟨found⟩
    rw [deliver,found]
    change (show Option Response from do guard (r.result id = r.result id); pure r) = _
    rw [AsyncEdge.allowed rfl]
    rfl

def wanted (c : Call) (id : Nat) :=
  if id = 0 then c.first.getD c.last else c.last

inductive Compare (c : Call) (a : Actor) (id dst : Nat) (out : Outcome) :
    Actor → List Op → Prop
  | fields : Delivered a id out (wanted c id).reply →
      Compare c a id dst out {a with checks := a.checks ++ [true,true]} [.settle dst unitResult]

theorem both_iff {v : Async.Value} {d : Bool} {e : Expect} :
    [v.same (.scalar e.value),decide (d = e.done)].all (fun b => b) = true ↔
      v = .scalar e.value ∧ d = e.done := by
  rw [List.all_cons,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    Async.Value.same_iff,decide_eq_true_iff]

theorem compare_iff {c a id dst out t ops} :
    compare c a id dst out = some (t,ops) ↔ Compare c a id dst out t ops := by
  constructor
  · intro ok
    rw [compare] at ok
    obtain ⟨r,h,ok⟩ := AsyncEdge.bind_some ok
    cases r with
    | reject => cases ok
    | item v d =>
      obtain ⟨_,pair,ok⟩ := AsyncEdge.bind_some ok
      obtain ⟨eq,same⟩ := both_iff.mp (AsyncEdge.guard_true pair)
      have yes := (Async.Value.same_iff ..).mpr eq
      cases ok
      rw [yes,decide_eq_true same]
      rw [eq,same] at h
      exact .fields (deliver_iff.mp h)
  · rintro ⟨seen⟩
    rw [compare,deliver_iff.mpr seen]
    let e := wanted c id
    have yes : (Async.Value.scalar e.value).same (.scalar e.value) = true :=
      (Async.Value.same_iff ..).mpr rfl
    unfold Expect.reply
    dsimp only [bind,Option.bind]
    unfold e wanted at yes
    unfold wanted
    rw [yes,decide_eq_true (Eq.refl _)]
    rfl

end JsProof.Test262.AsyncConstruct
