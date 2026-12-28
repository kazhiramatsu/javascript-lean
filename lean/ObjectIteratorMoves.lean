import ObjectIteratorDirect

/-!
Five ordered alternatives for a single live iterator record. These
rules have no return-method transition. The done test may throw or stop
without invoking any value getter, and a failing read preserves exactly
the state at that operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

variable {S : Type}

inductive Moved (ops : Hooks S) (value : Bool) (r : Record) (h : Heap S) :
    Move × Heap S → Prop where
  | callError {s err}
      (call : advance ops h r.iterator r.method = (.error (some err),s)) :
      Moved ops value r h (.failed .advance err,s)
  | doneError {obj s t err}
      (call : advance ops h r.iterator r.method = (.ok obj,s))
      (check : done ops s obj = (.error (some err),t)) :
      Moved ops value r h (.failed .done err,t)
  | complete {obj s t}
      (call : advance ops h r.iterator r.method = (.ok obj,s))
      (check : done ops s obj = (.ok true,t)) :
      Moved ops value r h (.exhausted,t)
  | valueError {obj s t u err}
      (call : advance ops h r.iterator r.method = (.ok obj,s))
      (check : done ops s obj = (.ok false,t))
      (pick : item ops value t obj = (.error (some err),u)) :
      Moved ops value r h (.failed .value err,u)
  | yielded {obj s t u v}
      (call : advance ops h r.iterator r.method = (.ok obj,s))
      (check : done ops s obj = (.ok false,t))
      (pick : item ops value t obj = (.ok v,u)) :
      Moved ops value r h (.item v,u)

variable {ops : Hooks S} {value : Bool} {r : Record} {h t : Heap S}
  {out other : Move × Heap S}

theorem Moved.run (move : Moved ops value r h out) : step ops value r h = some out := by
  rw [step_unfold]
  cases move with
  | callError call => rw [call]; rfl
  | doneError call check => rw [call]; dsimp only; rw [check]; rfl
  | complete call check => rw [call]; dsimp only; rw [check]; rfl
  | valueError call check pick =>
    rw [call]
    dsimp only
    rw [check]
    dsimp only
    rw [pick]
    rfl
  | yielded call check pick =>
    rw [call]
    dsimp only
    rw [check]
    dsimp only
    rw [pick]
    rfl

theorem step_iff : step ops value r h = some out ↔ Moved ops value r h out := by
  refine ⟨?_,Moved.run⟩
  rw [step_unfold]
  cases call : advance ops h r.iterator r.method with
  | mk result s =>
    cases result with
    | error err =>
      cases err <;> intro ok <;> cases ok
      exact .callError call
    | ok obj =>
      dsimp only
      cases check : done ops s obj with
      | mk d z =>
        cases d with
        | error err =>
          cases err <;> intro ok <;> cases ok
          exact .doneError call check
        | ok b =>
          cases b
          · dsimp only
            cases pick : item ops value z obj with
            | mk got u =>
              cases got with
              | error err =>
                cases err <;> intro ok <;> cases ok
                exact .valueError call check pick
              | ok v =>
                intro ok
                cases ok
                exact .yielded call check pick
          · intro ok
            cases ok
            exact .complete call check

theorem Moved.unique (a : Moved ops value r h out) (b : Moved ops value r h other) :
    out = other := Option.some.inj (a.run.symm.trans b.run)

theorem Moved.live (a : Moved ops value r h out) :
    out.1.finished = false ↔ ∃ v, out.1 = .item v := by
  cases a <;> first
    | exact ⟨fun _ => ⟨_,rfl⟩, fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun ⟨_,h⟩ => by cases h⟩

theorem done_no_value {obj : ObjectId} {s : Heap S} {v : Value}
    (call : advance ops h r.iterator r.method = (.ok obj,s))
    (check : Get ops.call s obj doneKey (.object obj) s.nodes.length (.normal v,t))
    (truthy : Properties.truthy v = true) :
    Moved ops value r h (.exhausted,t) := by
  apply Moved.complete call
  rw [done,read,get_iff.mp check]
  change (Except.ok (Properties.truthy v),t) = _
  rw [truthy]

theorem skip_no_value {obj : ObjectId} {s : Heap S}
    (call : advance ops h r.iterator r.method = (.ok obj,s))
    (check : done ops s obj = (.ok false,t)) : Moved ops false r h (.item (.object obj),t) :=
  .yielded call check rfl

theorem skip_cannot_fail_value {err} :
    ¬Moved ops false r h (.failed .value err,t) := by
  intro bad
  cases bad with
  | valueError _ _ pick => cases pick

theorem value_getter_error {obj s u err}
    (call : advance ops h r.iterator r.method = (.ok obj,s))
    (check : done ops s obj = (.ok false,t))
    (read : Get ops.call t obj valueKey (.object obj) t.nodes.length (.throwValue err,u)) :
    Moved ops true r h (.failed .value (.thrown err),u) := by
  apply Moved.valueError call check
  rw [item,Iteration.read,get_iff.mp read]
  rfl

end JsProof.Objects.Iteration
