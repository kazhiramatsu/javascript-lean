import Test262ParameterScopeCall

/-!
Record the initialized variable, saved body closure and later changes.
Only the post-call store is used when resolving assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

def writeLater (s : Store) (chain : Chain) (x : String) : Option Datum → Option Store
  | none => some s
  | some v => s.assign x chain (.value v)

structure Report where
  ready : Store
  localState : Store
  saved : Store
  returned : Store
  final : Store

def Program.run (p : Program) : Option Report := do
  let ready ← p.prepare
  let entry ← deliver p.target.status p.resume ready
  let localState ← entry.assign p.localName variables (.value p.localValue)
  let saved ← p.bodyProbe.save localState variables
  let returned ← writeLater saved variables p.localName p.later
  let final ← writeLater returned globals p.outer p.after
  return ⟨ready,localState,saved,returned,final⟩

structure Executed (p : Program) (r : Report) : Prop where
  setup : Prepared p r.ready
  invoke : deliver p.target.status p.resume r.ready = some r.ready
  localWrite : r.ready.assign p.localName variables (.value p.localValue) = some r.localState
  capture : p.bodyProbe.save r.localState variables = some r.saved
  localUpdate : writeLater r.saved variables p.localName p.later = some r.returned
  outerUpdate : writeLater r.returned globals p.outer p.after = some r.final

theorem executed {p : Program} {r} (ok : p.run = some r) : Executed p r := by
  rw [Program.run] at ok
  obtain ⟨ready,setup,ok⟩ := Defaults.splitBind ok
  obtain ⟨entry,go,ok⟩ := Defaults.splitBind ok
  obtain ⟨localState,wrote,ok⟩ := Defaults.splitBind ok
  obtain ⟨saved,captured,ok⟩ := Defaults.splitBind ok
  obtain ⟨returned,changed,ok⟩ := Defaults.splitBind ok
  obtain ⟨final,outer,done⟩ := Defaults.splitBind ok
  cases done
  have same := (delivered go).2
  rw [same] at go wrote
  exact ⟨prepared setup,go,wrote,captured,changed,outer⟩

def Check.actual (s : Store) (check : Check) : Option Datum := do
  let cell ← s.read check.name globals
  match check.invoke,cell with
  | true,.function f => f.invoke s
  | false,.value v => return v
  | _,_ => none

def Check.accepts (s : Store) (a : Check) : Bool :=
  (a.actual s).any (fun v => Harness.same v a.expected)

inductive Observed (s : Store) : Check → Prop where
  | direct : s.read name globals = some (.value v) → Observed s ⟨name,false,v⟩
  | invoked : s.read name globals = some (.function f) → f.invoke s = some v →
      Observed s ⟨name,true,v⟩

theorem actual {s c} (ok : Check.accepts s c = true) :
    c.actual s = some c.expected := by
  rw [Check.accepts] at ok
  cases result : c.actual s with
  | none => rw [result] at ok; cases ok
  | some v =>
    rw [result] at ok
    exact congrArg some ((Harness.same_iff _ _).mp ok)

theorem observed {s c} (ok : Check.accepts s c = true) : Observed s c := by
  have read := actual ok
  rw [Check.actual] at read
  obtain ⟨item,found,read⟩ := Defaults.splitBind read
  obtain ⟨name,doCall,v⟩ := c
  cases doCall with
  | false =>
    cases item with
    | value w => cases read; exact .direct found
    | function => cases read
  | true =>
    cases item with
    | value => cases read
    | function f => exact .invoked found read

inductive AllObserved (s : Store) : List Check → Prop where
  | done : AllObserved s []
  | next : Observed s c → AllObserved s rest → AllObserved s (c::rest)

theorem all_observed {s cs} (ok : List.all cs (Check.accepts s) = true) :
    AllObserved s cs := by
  induction cs with
  | nil => exact .done
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (observed ok.1) (ih ok.2)
end JsProof.Test262.ParameterScope
