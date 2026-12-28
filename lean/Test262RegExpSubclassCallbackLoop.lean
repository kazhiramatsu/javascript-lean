import Test262RegExpSubclassObserve

/-! Both loops share the same class and realm. The second table
resets count, and each closure sees the fresh array assigned to
the outer calls binding before the boxed subject is used. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback
open Objects
open Values (Text)
open StringScripts (World)
open RegExpSubclass (Row valid caption Observed ascii)
open StringCallbackLog (number field Reads field_read)

structure Goal where
  expectedCalls : Nat
  length : Nat
  checks : List Expected
  deriving Lean.ToExpr

def ordered : Nat → List Expected → Bool
  | _,[] => true
  | n,r :: rs => r.index == n && r.position ≤ 9007199254740991 &&
    Strings.allowed r.matched && Strings.allowed r.capture && ordered (n+1) rs

def Goal.valid (g : Goal) := g.expectedCalls ≤ 9007199254740991 &&
  g.length == g.checks.length && g.length ≤ 9007199254740991 && ordered 0 g.checks

structure Batch where
  rows : List Row
  goal : Goal
  deriving Lean.ToExpr

def Batch.valid (b : Batch) := !b.rows.isEmpty && b.goal.valid

structure Program where
  thrown : Text
  first : Batch
  second : Batch
  deriving Lean.ToExpr

def diagnostics (s : Text) :=
  Strings.allowed s && Strings.allowed (ascii "called -- " ++ s) &&
  Strings.allowed (ascii "actual -- " ++ s) && Strings.allowed (ascii "calls.length -- " ++ s)

def inspect (g : Goal) (n : Nat) (r : Row) (b : Binding) (actual : Text) (t : World) :
    Option World := do
  let msg ← caption n r true
  if diagnostics msg && decide (t.extra.ticks.length = g.expectedCalls ∧ actual = r.expected ∧
      field t b.log Assign.lengthKey = some (number g.length)) then
    assertRows b r.subject g.checks t
  else none

def Inspected (g : Goal) (n : Nat) (r : Row) (b : Binding) (actual : Text) (t u : World) :=
  Observed n g.expectedCalls r true actual t ∧ Reads t b.log Assign.lengthKey (number g.length) ∧
    Matches b r.subject g.checks t u

theorem inspected (ok : inspect g n r b actual t = some u) :
    Inspected g n r b actual t u := by
  obtain ⟨msg,built,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next good =>
    obtain ⟨safe,values⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨calls,equal,hit⟩ := of_decide_eq_true values
    have allowed := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1).1
    exact ⟨⟨msg,built,allowed,calls,equal⟩,field_read hit,checkedRows more⟩
  next => cases more

def call (strict : Bool) (thrown : Text) : RegExpSubclass.ForOf.Call Goal := fun g n h r => do
  if valid r n then
    let (x,u) ← RegExpSubclass.create r.pattern r.flags h
    let env ← prepare strict r u
    let (result,t) ← RegExpSubclass.invoke (methods thrown env.binding) x
      (.object env.boxed) (.object env.binding.function) env.heap
    inspect g n r env.binding result t
  else none

def Body (strict : Bool) (thrown : Text) : RegExpSubclass.ForOf.Body Goal := fun g n h r z =>
  valid r n = true ∧ ∃ x u env result t, RegExpSubclass.Created r.pattern r.flags h x u ∧
    Prepared strict r u env ∧
    RegExpSubclass.Called (methods thrown env.binding) x (.object env.boxed)
      (.object env.binding.function) env.heap result t ∧ Inspected g n r env.binding result t z

theorem assessed (ok : call strict thrown g n h r = some z) : Body strict thrown g n h r z := by
  unfold call at ok
  split at ok
  next valid =>
    obtain ⟨⟨x,u⟩,fresh,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨env,ready,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨result,t⟩,ran,last⟩ := Assign.bind_some_iff.mp more
    exact ⟨valid,x,u,env,result,t,RegExpSubclass.created fresh,prepared ready,
      RegExpSubclass.called ran,inspected last⟩
  next => cases ok

def plan (p : Program) :=
  RegExpSubclass.ForOf.events false p.first.goal p.first.rows ++
  RegExpSubclass.ForOf.events false p.second.goal p.second.rows

def admissible (p : Program) := Strings.allowed p.thrown && p.first.valid && p.second.valid

def checkMode (strict : Bool) (p : Program) :=
  admissible p && (RegExpSubclass.ForOf.run (call strict p.thrown) initial (plan p)).isSome

def check (p : Program) := checkMode false p && checkMode true p

def Verified (strict : Bool) (p : Program) :=
  RegExpSubclass.Installed ∧ admissible p = true ∧
    ∃ t, RegExpSubclass.ForOf.Ran (Body strict p.thrown) initial (plan p) t

theorem verified (ok : checkMode strict p = true) : Verified strict p :=
  ⟨RegExpSubclass.installed,(Bool.and_eq_true_iff.mp ok).1,
    RegExpSubclass.ForOf.checked assessed (Bool.and_eq_true_iff.mp ok).2⟩

theorem both (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases strict
  · exact verified a
  · exact verified b

end JsProof.Test262.RegExpSubclassCallback
