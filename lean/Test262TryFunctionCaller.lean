import Test262TryFunctionBody

/-!
A caller with an explicit post-call sentinel requires an escaping throw. The alternative form requires an actual successful call even if the caller has an empty catch. The enclosing handler sees all completed writes and skips the normal-only assertion path on error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFunction
open TryLoop (Store Code Monitored Stmt compile)
open GeneratorMeta (unpack repack)

abbrev Answer := Except TryLoop.Value TryLoop.Value

def assignment (id : Nat) (answer : Answer) : Code := fun _ t => some (install id answer t)

theorem assignment_safe (id : Nat) (a : Answer) : Monitored (assignment id a) := by
  intro scope s out ok
  cases ok
  exact Nat.le_of_eq (post_failed ..).symm

structure Caller where
  parameter : Option TryLoop.Parameter
  expectsThrow : Bool
  inside : Stmt
  handler : Stmt
  after : Stmt
  deriving Lean.ToExpr

def Caller.matchesResult (c : Caller) : Answer → Bool
  | .ok _ => !c.expectsThrow
  | .error _ => c.expectsThrow

def Caller.attempt (id : Nat) (answer : Answer) (c : Caller) : Code :=
  TryLoop.sequence (assignment id answer) (compile c.inside)

def Caller.continueWith (id : Nat) (answer : Answer) (c : Caller) : Code :=
  match c.parameter with
  | none => c.attempt id answer
  | some name => fun scope =>
    TryFlow.run .undef (c.attempt id answer scope)
      (TryLoop.handler (.clause (some name)) (compile c.handler) scope) none

def Caller.observe (id : Nat) (answer : Answer) (c : Caller) : Code :=
  TryLoop.sequence (c.continueWith id answer) (compile c.after)

theorem thrown_skips (id : Nat) (x : TryLoop.Value) (c : Caller) (scope s) :
    c.attempt id (.error x) scope s = some (.thrown x,s) := rfl

theorem caught_iff {id : Nat} {x : TryLoop.Value} {c : Caller} {scope s out name}
    (tag : c.parameter = some name) :
    c.continueWith id (.error x) scope s = some out ↔
    ∃ t, compile c.handler (TryLoop.enter (some name) x scope)
          {s with caught := s.caught+1} = some t ∧ TryFlow.restore .undef t = out := by
  rw [Caller.continueWith,tag]
  exact TryFlow.run_iff.trans (TryFlow.caught_iff (thrown_skips id x c scope s))

theorem caller_safe (id : Nat) (a : Answer) (c : Caller) :
    Monitored (c.observe id a) := by
  have tried : Monitored (c.attempt id a) :=
    TryLoop.monitored_sequence (assignment_safe id a) (TryLoop.monitored c.inside)
  refine TryLoop.monitored_sequence ?_ (TryLoop.monitored c.after)
  intro scope s out
  cases tag : c.parameter with
  | none => rw [Caller.continueWith,tag];exact tried scope s out
  | some name =>
    rw [Caller.continueWith,tag]
    intro ok
    obtain ⟨r,t,one,two,three⟩ := TryFlow.run_iff.mp ok
    have first := tried _ _ _ one
    have second := TryLoop.handle_failed (TryLoop.monitored _) two
    cases three
    exact Nat.le_trans first second

structure Row where
  id : Nat
  hasCounter : Bool
  body : Body
  caller : Caller
  deriving Lean.ToExpr

def Row.pre (r : Row) (s : Store) : Store :=
  let s := s.put (.x r.id) .undef
  let s := if r.hasCounter then s.put (.c r.id) (.integer 0) else s
  if r.caller.parameter.isSome then enter s else s

theorem pre_failed (r : Row) (s : Store) : (r.pre s).failed = s.failed := by
  unfold Row.pre
  cases r.hasCounter <;> cases r.caller.parameter <;> rfl

def Row.run (r : Row) (s : Store) : Option Store := do
  let (a,t) ← r.body.invoke (r.pre s)
  guard (r.caller.matchesResult a)
  let (.normal (some .undef),u) ← r.caller.observe r.id a [] t | none
  pure u

def Row.Proved (r : Row) (s u : Store) : Prop :=
  ∃ a t, r.body.Called (r.pre s) a t ∧ r.caller.matchesResult a = true ∧
    r.caller.observe r.id a [] t = some (.normal (some .undef),u)

theorem row_iff {r : Row} {s u} : r.run s = some u ↔ r.Proved s u := by
  constructor
  · intro ok
    obtain ⟨⟨a,t⟩,call,ok⟩ := unpack ok
    obtain ⟨_,good,ok⟩ := unpack ok
    obtain ⟨⟨status,w⟩,out,last⟩ := unpack ok
    cases status with
    | normal v =>
      cases v with
      | some value =>
        cases value with
        | undef => cases last;exact ⟨a,t,invoke_iff.mp call,GeneratorMeta.guarded good,out⟩
        | _ => cases last
      | none => cases last
    | _ => cases last
  · rintro ⟨a,t,call,good,out⟩
    refine repack (invoke_iff.mpr call) (repack (x := ()) ?_ (repack out rfl))
    unfold guard;rw [ite_eq_left good];rfl

theorem Row.Proved.preserve {r : Row} {s t} (ok : r.Proved s t) :
    s.failed ≤ t.failed := by
  obtain ⟨a,w,ran,_,hit⟩ := ok
  have pre := ran.preserve
  rw [pre_failed] at pre
  exact Nat.le_trans pre (caller_safe r.id a r.caller [] w _ hit)

end JsProof.Test262.TryFunction
