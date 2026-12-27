import Test262WrapperOperators

/-! Dependency tracking for implementation-defined date parsing.
A successful execution records whether it needed a host result.
This dependency is determined by the observed conversion path. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects
open Values (Datum Number Text)

abbrev Host := Text → Number

def HostAgreement (used : Bool) (host : Host) : Prop :=
  used = true → host (Assignments.ascii "foo") = .nan

theorem independent (host : Host) : HostAgreement false host := fun impossible => by cases impossible

inductive Expected where
  | value (d : Datum)
  | typeError
  | harness
  deriving Repr, Lean.ToExpr

def Result.seen (host : Host) : Result → Expected
  | .typeError => .typeError
  | .harness => .harness
  | .value d => .value d
  | .dateText t => .value (.number (host t))

def assess : Result → Expected → Option Bool
  | .typeError,.typeError | .harness,.harness => some false
  | .value v,.value w => if Harness.same v w then some false else none
  | .dateText t,.value w =>
    if t = Assignments.ascii "foo" ∧ w = .number .nan then some true else none
  | _,_ => none

theorem assessed (ok : assess answer expected = some used)
    (allowed : HostAgreement used host) : answer.seen host = expected := by
  unfold assess at ok
  split at ok
  · rfl
  · rfl
  · split at ok
    next equal => exact congrArg Expected.value ((Harness.same_iff _ _).mp equal)
    next => cases ok
  · split at ok
    next yes =>
      cases ok
      rw [Result.seen,yes.1,yes.2,allowed rfl]
    next => cases ok
  · cases ok

theorem time_requires_host (ok : assess (.dateText t) expected = some used) :
    used = true ∧ t = Assignments.ascii "foo" ∧ expected = .value (.number .nan) := by
  cases expected with
  | value =>
    rw [assess] at ok
    split at ok
    next yes => cases ok;exact ⟨rfl,yes.1,congrArg Expected.value yes.2⟩
    next => cases ok
  | _ => cases ok

inductive Command where
  | edit (step : Edit)
  | test (x : Subject) (use : Use) (expected : Expected)
  | count (k : Counter) (n : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  body : List Command
  deriving Repr, Lean.ToExpr

def step (family : Family) (h : World) : Command → Option (World × Bool)
  | .edit e => do return (← edit family h e,false)
  | .test x use expected => do
    guard (x.family = family)
    let (out,t) ← convert h x use.hint
    let r ← finish use out
    return (t,← assess r expected)
  | .count k n =>
    if count k h.extra.log = n ∧ n ≤ 9007199254740992 then some (h,false) else none

inductive Step (host : Host) (family : Family) (h : World) : Command → World → Prop where
  | edit : Edited family h e t → Step host family h (.edit e) t
  | test : x.family = family → Converts h x use.hint (out,t) → finish use out = some r →
      r.seen host = expected → Step host family h (.test x use expected) t
  | count : count k h.extra.log = n → n ≤ 2^53 →
      Number.ofNat (count k h.extra.log) = Number.ofNat n → Step host family h (.count k n) h

theorem step_correct (ok : step family h cmd = some (t,used))
    (allows : HostAgreement used host) : Step host family h cmd t := by
  cases cmd with
  | edit =>
    rw [step] at ok
    obtain ⟨_,done,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest;exact .edit (edit_sound done)
  | count =>
    rw [step] at ok
    split at ok
    next same => cases ok;exact .count same.1 same.2 (congrArg Number.ofNat same.1)
    next => cases ok
  | test =>
    rw [step,guard] at ok
    split at ok
    next correct =>
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨_,_⟩,ran,after⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,found,last⟩ := Assign.bind_some_iff.mp after
      obtain ⟨_,tested,finish⟩ := Assign.bind_some_iff.mp last
      cases finish
      exact .test correct (converts_iff.mp ran) found (assessed tested allows)
    next => cases ok

end JsProof.Test262.Wrappers
