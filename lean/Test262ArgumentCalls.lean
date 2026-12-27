import Test262CallDrive
import Test262CallSelect
import Test262CallList

/-! Source certificates include method selection, left-to-right
argument expansion, entry of the saved body, every SameValue assertion
and the final counter observation. Async calls have two required
reactions. A rejected first request cannot satisfy the observer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls
open AsyncDelegate (Machine Runs)
open AsyncParams (launch plan deliveries Finished)

abbrev parse := Read.program

def Program.check (p : Program) (asyncFlag : Bool) : Bool :=
  decide (p.method.kind.asynchronous = asyncFlag) &&
  decide (p.initial < 9007199254740992) &&
  !p.method.checks.isEmpty && (select p.method.form p.route).isSome &&
  (evaluate p.binding p.inputs).any (drive p)

structure Execution (p : Program) (asyncFlag : Bool) (selected : Selected) (xs : List V) : Prop where
  harness : p.method.kind.asynchronous = asyncFlag
  exactCount : p.initial < 9007199254740992
  observed : p.method.checks.isEmpty = false
  picked : select p.method.form p.route = some selected
  supplied : Evaluated p.binding p.inputs xs
  entered : Enters xs p.method.kind p.next xs
  assertions : Checked xs p.method.checks
  final : p.initial + 1 = p.after

def Program.Passes (p : Program) (asyncFlag : Bool) : Prop :=
  ∃ picked xs, Execution p asyncFlag picked xs

variable {p : Program} {asyncFlag : Bool} {picked : Selected} {xs : List V}

theorem check_program : p.check asyncFlag = true ↔ p.Passes asyncFlag := by
  simp only [Program.check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨tag,bound⟩,asked⟩,ready⟩,ok⟩
    cases lookup : select p.method.form p.route with
    | none => rw [lookup] at ready; cases ready
    | some target =>
      cases supplied : evaluate p.binding p.inputs with
      | none => rw [supplied] at ok; cases ok
      | some args =>
        rw [supplied,Option.any_some] at ok
        obtain ⟨ran,checks,count⟩ := drive_iff.mp ok
        exact ⟨target,args,tag,bound,asked,lookup,evaluate_iff.mp supplied,ran,checks,count⟩
  · rintro ⟨target,args,run⟩
    rw [run.picked,evaluate_iff.mpr run.supplied,Option.any_some]
    exact ⟨⟨⟨⟨run.harness,run.exactCount⟩,run.observed⟩,rfl⟩,
      drive_iff.mpr ⟨run.entered,run.assertions,run.final⟩⟩

theorem Execution.unique {other : Selected} {ys : List V}
    (first : Execution p asyncFlag picked xs) (second : Execution p asyncFlag other ys) :
    picked = other ∧ xs = ys :=
  ⟨Option.some.inj (first.picked.symm.trans second.picked),first.supplied.unique second.supplied⟩

theorem Execution.calls (run : Execution p asyncFlag picked xs) :
    picked.id = 3 ∧ (p.route = .memberThenSave → picked.saved = some picked.id) ∧
    (p.next = true ↔ p.method.kind ≠ .function) ∧ p.after = p.initial + 1 :=
  ⟨(selection run.picked).1,(selection run.picked).2,run.entered.requested,run.final.symm⟩

def Reported (s t : Machine) : Prop :=
  launch (.success true) .success = some s ∧
  Runs s (plan (.success true) .success true) t ∧
  Finished (.success true) .success true t ∧
  deliveries (.success true) .success true = [Async.undef]

theorem Execution.notified (run : Execution p true picked xs) :
    p.method.kind = .asyncGenerator ∧ p.next = true ∧
    result (checked xs p.method.checks) = .success true ∧
    counter p.initial (checked xs p.method.checks) = p.after ∧ ∃ s t, Reported s t := by
  have kind : p.method.kind = .asyncGenerator := by
    have h := run.harness
    cases eq : p.method.kind <;> rw [eq] at h <;> cases h <;> rfl
  have request := run.entered.requested.mpr (by rw [kind]; intro e; cases e)
  rw [checked_iff.mpr run.assertions]
  obtain ⟨s,t,first,done,final⟩ := AsyncParams.total (.success true) .success true
  exact ⟨kind,request,rfl,run.final,s,t,first,done,final,rfl⟩

def Pass (asyncFlag strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes asyncFlag

theorem pass (asyncFlag : Bool) {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check asyncFlag = true) (strict : Bool) :
    Pass asyncFlag strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,parsed,check_program.mp ok⟩

theorem Pass.effects {strict : Bool} {raw : String} (holds : Pass asyncFlag strict raw) :
    ∃ ts p target args, LexedWith lexAll strict raw ts ∧ parse ts = some p ∧
      Execution p asyncFlag target args ∧ target.id = 3 ∧
      (∀ c ∈ p.method.checks, read (Objects.Arguments.visible 0 args) c.key = some c.expected) ∧
      (asyncFlag = true → ∃ s t, Reported s t) := by
  obtain ⟨ts,p,tokens,parsed,target,args,run⟩ := holds
  refine ⟨ts,p,target,args,tokens,parsed,run,run.calls.1,fun _ mem => run.assertions.visible mem,?_⟩
  intro flag
  cases flag
  exact run.notified.2.2.2.2

end JsProof.Test262.ArgumentCalls
