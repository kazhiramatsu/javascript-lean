import Test262StringReplacePlainDispatch

/-! A successful Script observes the same expected string and
callback positions in both protocols. Each protocol retains its own
post-call heap, including any transient boxing allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)

def validate (x : Invocation) (h : World) (s : Text) : Option Bool := do
  let before ← invoke .es2025 x h
  let after ← invoke .tc39_3009 x h
  return decide (before.result = .normal s ∧ after.result = .normal s ∧
    before.attempted = after.attempted)

def Validated (x : Invocation) (h : World) (s : Text) :=
  ∃ before after, Invoked .es2025 x h before ∧ Invoked .tc39_3009 x h after ∧
    before.result = .normal s ∧ after.result = .normal s ∧ before.attempted = after.attempted

theorem validated (ok : validate x h s = some true) : Validated x h s := by
  obtain ⟨before,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨after,b,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨before,after,invoked a,invoked b,of_decide_eq_true (Option.some.inj done)⟩

def execute (p : Program) : Option Bool := do
  let (x,h) ← prepare p
  validate x h p.expected

def check (p : Program) := (execute p).getD false

def Verified (p : Program) := ∃ x h, Prepared p x h ∧ Validated x h p.expected

theorem verified (ok : check p = true) : Verified p := by
  have good : execute p = some true := by
    unfold check at ok
    cases e : execute p with
    | none => rw [e] at ok;cases ok
    | some => rw [e] at ok; exact congrArg some ok
  obtain ⟨⟨x,h⟩,setup,ran⟩ := Assign.bind_some_iff.mp good
  exact ⟨x,h,prepared setup,validated ran⟩

end JsProof.Test262.StringReplacePlain
