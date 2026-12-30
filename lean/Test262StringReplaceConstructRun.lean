import Test262StringReplaceConstructDispatch

/-! Host permission is explicit and the checked program preserves
the source of every created function. The two protocols must return
the expected string and attempt the same callback positions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open JsProof.Test262.DynamicFunction (Host)

def validate (h : World) (x : Invocation) (s : Text) : Option Bool := do
  let a ← invoke .es2025 h x
  let b ← invoke .tc39_3009 h x
  return decide (a.result = .normal s ∧ b.result = .normal s ∧ a.attempted = b.attempted)

def Validated (h : World) (x : Invocation) (s : Text) :=
  ∃ a b, Invoked .es2025 h x a ∧ Invoked .tc39_3009 h x b ∧
    a.result = .normal s ∧ b.result = .normal s ∧ a.attempted = b.attempted

theorem validated (ok : validate h x s = some true) : Validated h x s := by
  obtain ⟨a,before,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,after,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨a,b,invoked before,invoked after,of_decide_eq_true (Option.some.inj done)⟩

def execute (host : Host) (p : Program) : Option Bool := do
  let (x,h) ← prepare host p
  validate h x p.expected

def check (p : Program) := (execute permit p).getD false

def Verified (p : Program) := ∃ x h, Prepared permit p x h ∧ Validated h x p.expected

theorem verified (ok : check p = true) : Verified p := by
  have good : execute permit p = some true := by
    unfold check at ok
    cases e : execute permit p with
    | none => rw [e] at ok;cases ok
    | some => rw [e] at ok; exact congrArg some ok
  obtain ⟨⟨x,h⟩,setup,ran⟩ := Assign.bind_some_iff.mp good
  exact ⟨x,h,prepared setup,validated ran⟩

theorem Verified.source (ok : Verified p) :
    ∃ h s t c, Objects.DynamicFunction.Prepared evaluate convert h (arguments p.argument)
      (.ok s,t) ∧ permitted s ∧ Compiled s c := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,create,_⟩,_⟩ := ok
  obtain ⟨_,_,made,policy,code⟩ := origin create
  exact ⟨_,_,_,_,made,policy,code⟩

end JsProof.Test262.StringReplaceConstruct
