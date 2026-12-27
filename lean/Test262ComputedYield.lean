import Test262ComputedYieldRead

/-!
The closed driver calls next with no argument, including at every
computed key. A suspension therefore resumes with undefined. No user
statement runs in the loop between the result's done test and the next
call. Every element and assertion consumes exactly one such suspension.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.YieldKeys
open Values Objects

open WithComputed (Stage State Item Assertion)

structure ResultValue where
  value : Datum
  done : Bool
  deriving Repr, DecidableEq

def pause (n : Nat) : ResultValue := ⟨.number (.ofNat n),false⟩

def returned : ResultValue := ⟨.undef,true⟩

def replies (values : List Nat) : List ResultValue :=
  values.map pause ++ [returned]

def continueLoop (r : ResultValue) : Bool := r.done == false

theorem pause_continues (n : Nat) : continueLoop (pause n) = true := rfl

theorem return_stops : continueLoop returned = false := rfl

theorem calls (values : List Nat) : (replies values).length = values.length + 1 := by
  rw [replies,List.length_append,List.length_map]
  rfl

def acceptsResume (keyExpr : WithComputed.Expression) (sent : Datum) : Prop :=
  ∀ g, keyExpr.eval g = some (.undef,g) ∧ sent = .undef

theorem resumes (g : WithComputed.Global) : key.eval g = some (.undef,g) := rfl

theorem key_resumes {i : Item} (same : i.key = key) :
    acceptsResume i.key .undef := by
  intro g
  rw [same]
  exact ⟨resumes _,rfl⟩

-- A phase is either waiting for the next computed name, or waiting for
-- the next assertion's indexed reference. Once all names are collected
-- the actual class definition finishes and constructs any new object.
inductive Phase where
  | naming (stage : Stage) (remaining : List Item)
  | testing (state : State) (remaining : List Assertion)
  deriving Repr

inductive Driver (subject : WithComputed.Subject) (checks : List Assertion) :
    Phase → List ResultValue → State → Prop where
  | done : Driver subject checks (.testing s []) [returned] s
  | naming {item : Item} : acceptsResume item.key .undef → Stage.step start item = some next →
      Driver subject checks (.naming next tail) outputs final →
      Driver subject checks (.naming start (item::tail)) (pause n::outputs) final
  | built {s : State} : Stage.finish stage subject = some s.heap → s.global = stage.global →
      Driver subject checks (.testing s checks) outputs final →
      Driver subject checks (.naming stage []) outputs final
  | testing : usesIndex a = true → WithComputed.sample s a = some (v,next) →
      Harness.Returns (some true) v a.expected.datum →
      Driver subject checks (.testing next rest) outputs final →
      Driver subject checks (.testing s (a::rest)) (pause n::outputs) final

theorem afterBuild {subject checks s tests final} {emitted : List Nat}
    (ok : WithComputed.Completes s tests final)
    (indexes : tests.all usesIndex = true)
    (count : tests.length = emitted.length) :
    Driver subject checks (.testing s tests) (replies emitted) final := by
  induction ok generalizing emitted with
  | done =>
    cases emitted with
    | nil => exact .done
    | cons => cases count
  | step value accepted _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at indexes
    cases emitted with
    | nil => cases count
    | cons n vals =>
      exact .testing indexes.1 value accepted
        (ih indexes.2 (Nat.succ.inj count))

theorem duringBuild {subject stage tasks ready} {s : State} {tests final} {emitted : List Nat}
    (ok : WithComputed.collect stage tasks = some ready)
    (finish : ready.finish subject = some s.heap) (global : s.global = ready.global)
    (assertions : WithComputed.Completes s tests final)
    (keys : tasks.all (fun item => decide (item.key = key)) = true)
    (indexes : tests.all usesIndex = true)
    (count : tasks.length + tests.length = emitted.length) :
    Driver subject tests (.naming stage tasks) (replies emitted) final := by
  induction tasks generalizing stage emitted with
  | nil =>
    cases ok
    rw [List.length_nil,Nat.zero_add] at count
    exact .built finish global (afterBuild assertions indexes count)
  | cons i rest ih =>
    rw [WithComputed.collect] at ok
    obtain ⟨next,step,more⟩ := splitBind ok
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at keys
    rw [List.length_cons,Nat.succ_add] at count
    cases emitted with
    | nil => cases count
    | cons n vals =>
      exact .naming (key_resumes keys.1) step (ih more keys.2 (Nat.succ.inj count))

def Program.check (p : Program) : Bool := p.valid && p.source.check

def Program.Passed (p : Program) : Prop :=
  p.valid = true ∧ p.source.success ∧
    ∃ initial final, WithComputed.start p.source.global p.source.subject = some initial ∧
      Driver p.source.subject p.source.statements (.naming initial p.source.items) (replies p.yielded) final

theorem Program.sound {p : Program} (ok : p.check = true) : p.Passed := by
  rw [check,Bool.and_eq_true] at ok
  have success := p.source.check_iff.mp ok.2
  refine ⟨ok.1,success,?_⟩
  obtain ⟨s,final,setup,done⟩ := success
  obtain ⟨initial,ready,_,start,collect,_,global,finished⟩ := setup
  have valid := ok.1
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
  exact ⟨initial,final,start,duringBuild collect finished global done valid.1.1.2
    valid.1.2 (of_decide_eq_true valid.2)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts, ∃ p : Program, ∃ body tokens, LexedWith lexAll strict effective ts ∧
    Read.body ts = some body ∧ Read.Lowered [] body tokens p.yielded ∧
    WithComputed.parse tokens = some p.source ∧ p.Passed

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨inside,raw,host,lower,active⟩ := parsed read
  exact ⟨ts,p,inside,raw,lexedWith lexAll bind comment tokens strict,
    host,lower,active,Program.sound ok⟩
end JsProof.Test262.Classes.YieldKeys
