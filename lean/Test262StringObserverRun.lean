import Test262StringObserverExpected

/-! A successful check derives the result and the sequence of writes
from the same invocation. The expected expression is evaluated only on
the resulting heap. It cannot affect the selection of any method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringObserver
open Objects
open Values (Text)

structure Call where
  initialLog : Text
  factory : Factory
  decls : List Decl
  method : String
  receiver : String
  arguments : List String
  deriving Repr, Lean.ToExpr

def Call.setup (a : Call) := instantiate a.factory (initial a.initialLog) a.decls

def Call.run (a : Call) : Option (Strings.Build.Report State) := do
  let h := a.setup
  let m ← StringBuild.method a.method
  let i ← resolve h a.receiver
  let vs ← args h a.arguments
  m.run StringBuild.capacity ops h (.object i) vs

structure Program where
  call : Call
  result : Text
  log : Expected
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  match p.call.run with
  | some ⟨.value s,t,_⟩ => decide (s = p.result) && decide (expected t p.log = some t.extra.log)
  | _ => false

def Verified (p : Program) : Prop :=
  let a := p.call
  let h := a.setup
  ∃ m i vs t events calls, StringBuild.method a.method = some m ∧ StringBuild.Listed m ∧
    resolve h a.receiver = some i ∧ args h a.arguments = some vs ∧
    Strings.Build.Execution ops h (m.recipe StringBuild.capacity (.object i) vs)
      ⟨.value p.result,t,events⟩ ∧ Text.Representable p.result ∧
    History h calls t ∧ t.nodes = h.nodes ∧ t.extra.locals = h.extra.locals ∧
    t.extra.bodies = h.extra.bodies ∧ t.extra.log = a.initialLog ++ messages calls ∧
    p.log.Computed t t.extra.log

theorem verified (ok : check p = true) : Verified p := by
  rw [check] at ok
  cases ran : p.call.run with
  | none => rw [ran] at ok;cases ok
  | some out =>
    rw [ran] at ok
    obtain ⟨result,t,events⟩ := out
    cases result with
    | value s =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,seen⟩ := ok
      obtain ⟨m,method,rest⟩ := Assign.bind_some_iff.mp ran
      obtain ⟨i,recv,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨vs,arguments,built⟩ := Assign.bind_some_iff.mp rest
      have proof := Strings.Build.run_iff.mp built
      obtain ⟨calls,history⟩ := tracks.build proof
      obtain ⟨nodes,locals,bodies,log⟩ := history.frame
      refine ⟨m,i,vs,t,events,calls,method,StringBuild.specified _,recv,arguments,
        proof,Strings.Build.normal_text built,history,nodes,locals,bodies,?_,computed seen⟩
      change t.extra.log = p.call.setup.extra.log ++ messages calls at log
      rw [log,Call.setup,setup_log]
      rfl
    | _ => cases ok

end JsProof.Test262.StringObserver
