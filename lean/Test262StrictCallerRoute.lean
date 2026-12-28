import Test262StrictCallerWorld

/-! The operational relation exposes the call chain from the assertion
callback to the strict leaf. There are no catches in these wrappers.
After each entered call an abrupt completion propagates unchanged.
No successful `new` result or setter assignment can follow the throw. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StrictCaller

def eligible (x : String) : List Frame → Bool
  | [] => true
  | .dynamic kind s :: more => more.isEmpty && kind.parsed s x
  | .accessor _ _ _ none .read :: more => eligible x more
  | .accessor _ _ _ (some _) (.write _) :: more => eligible x more
  | .accessor .. :: _ => false
  | _ :: more => eligible x more

inductive Propagates (x : String) : List Frame → Prop where
  | leaf : Propagates x []
  | call : Propagates x more → Propagates x (.named labelName declared .call :: more)
  | construct : Propagates x more → Propagates x (.named labelName declared .construct :: more)
  | invoke : Propagates x more → Propagates x (.immediate :: more)
  | allocate : Propagates x more → Propagates x (.constructed result :: more)
  | get : Propagates x more → Dispatch (.string key) literal .read →
      Propagates x (.accessor labelName key literal none .read :: more)
  | set : Propagates x more → Dispatch (.string key) literal (.write n) →
      Propagates x (.accessor labelName key literal (some arg) (.write n) :: more)
  | dynamic : kind.Body source x → Propagates x [.dynamic kind source]

theorem propagate (x : String) {frames : List Frame}
    (ok : eligible x frames = true) : Propagates x frames := by
  induction frames with
  | nil => exact .leaf
  | cons f more ih =>
    cases f with
    | named name declared action =>
      cases action with
      | call => exact .call (ih ok)
      | construct => exact .construct (ih ok)
    | immediate => exact .invoke (ih ok)
    | constructed result => exact .allocate (ih ok)
    | accessor name key literal arg op =>
      cases arg <;> cases op
      · exact .get (ih ok) (dispatched ..)
      · cases ok
      · cases ok
      · exact .set (ih ok) (dispatched ..)
    | dynamic kind source =>
      rw [eligible,Bool.and_eq_true] at ok
      cases more with
      | nil => exact .dynamic (compiled_body ok.2)
      | cons _ _ => cases ok.1

def Program.admits (p : Program) := p.scope && eligible p.name p.frames

theorem Program.resolved {p : Program} (ok : p.admits = true) :
    BoundInvocation.distinct (p.name :: p.frames.flatMap Frame.names) = true ∧
    p.owner = p.name ∧ p.target = p.name ∧ Propagates p.name p.frames := by
  rw [admits,scope,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1,of_decide_eq_true ok.1.1.2,of_decide_eq_true ok.1.2,propagate _ ok.2⟩

end JsProof.Test262.StrictCaller
