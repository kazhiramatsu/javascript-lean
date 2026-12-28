import Test262AsyncIteratorRejectHarness

/-!
Independent rejection checks. Failure to observe a constructor,
a pending reaction, a host rejection or a second $DONE all prevent
acceptance. Require a complete reaction derivation even when the test
did not await the result of its last assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Assertion

open AsyncFromSync (Machine Message)


variable {α β σ : Type} {model : Model α β σ} {s t : World α β σ}

theorem class_checked {actual expected id}
    (ok : identifies id (Constructor.failure id actual) expected = true) : actual = expected := by
  cases actual <;> cases expected <;> first | rfl | exact ctor_eq (of_decide_eq_true ok)

theorem distinguishes {dst id : Nat} {expected actual}
    (ok : inspect s dst id expected (Constructor.failure id actual) = some t) :
    actual = expected ∧ t.extra.approvals = s.extra.approvals ++ [expected] := by
  obtain ⟨_,test,rest⟩ := unpack ok
  have eq := class_checked (guarded test)
  obtain ⟨_,_,rest⟩ := unpack rest
  cases rest
  exact ⟨eq,rfl⟩

theorem no_normal {dst id ctor x} :
    inspect s dst id ctor (.fulfilled x) = none := by
  cases ctor <;> rfl

theorem queued {i j} (state : World α β σ) :
    (establish state i j).tasks.queue = state.tasks.queue ++ [(.client i j .install,unit)] ∧
    (establish state i j).extra = state.extra := ⟨rfl,rfl⟩

theorem never_inline {src dst k} (ok : waitOn s src dst k = some t) :
    s.extra = t.extra ∧ (t.tasks.queue = s.tasks.queue ∨
      ∃ r, t.tasks.queue = s.tasks.queue ++ [(.client src dst k,r)]) := by
  obtain ⟨_,registered,ok⟩ := unpack ok
  cases ok;exact ⟨rfl,Async.State.no_inline registered⟩

theorem detached_last {c : Case α} {cs main}
    (separate : c.place = .detached) (ok : drive model s main (c::cs) = some t) : cs = [] := by
  obtain ⟨⟨_,_,_⟩,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,_,rest⟩ := unpack rest
  rw [separate] at rest
  obtain ⟨_,tested,_⟩ := unpack rest
  cases cs with
  | nil => rfl
  | cons => cases tested

def complete (cs : List (Case α)) (s : World α β σ) : Bool :=
  !cs.isEmpty && s.active.isNone && s.tasks.unhandled.isEmpty &&
    decide (s.extra.reports = [[]]) && decide (s.extra.approvals = cs.map Case.expected)

def run (model : Model α β σ) (cs : List (Case α)) : Option (World α β σ) := do
  let s ← start model cs
  let t ← (AsyncFromSync.engine (handle model)).run s 96
  guard (complete cs t)
  return t

def Passed (model : Model α β σ) (cs : List (Case α)) (t : World α β σ) : Prop :=
  ∃ s js, start model cs = some s ∧
    Reactions.Runs (AsyncFromSync.engine (handle model)) s js t ∧
    js.length ≤ 96 ∧ complete cs t = true

variable {cs : List (Case α)}

theorem run_iff : run model cs = some t ↔ Passed model cs t := by
  constructor
  · intro hit
    obtain ⟨s,made,ok⟩ := unpack hit
    obtain ⟨u,ran,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    obtain ⟨js,steps,bound⟩ := Reactions.Engine.sound ran
    exact ⟨s,js,made,steps,bound,guarded valid⟩
  · rintro ⟨s,js,made,ran,bound,ok⟩
    have exec : (AsyncFromSync.engine (handle model)).run s 96 = some t := by
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le bound
      rw [e];exact ran.replay extra
    refine repack made (repack exec (repack (x:=()) ?_ rfl))
    rw [ok];rfl

theorem Passed.effects (ok : Passed model cs t) :
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.extra.reports = [[]] ∧
      t.extra.approvals = cs.map Case.expected := by
  obtain ⟨_,_,_,ran,_,checked⟩ := ok
  unfold complete at checked
  repeat rw [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨_,empty⟩,reports⟩,approvals⟩ := checked
  have quiet : t.tasks.unhandled = [] := by
    cases e : t.tasks.unhandled with
    | nil => rfl
    | cons => rw [e] at empty;cases empty
  exact ⟨ran.empty,quiet,of_decide_eq_true reports,of_decide_eq_true approvals⟩

theorem Passed.unique (a : Passed model cs t) (b : Passed model cs s) : t = s :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end Assertion
end JsProof.Test262.AsyncIteratorReject
