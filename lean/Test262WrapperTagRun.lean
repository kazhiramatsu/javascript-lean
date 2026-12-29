import Test262WrapperTagMutation

set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperTag
open Values (Text)
open WrapperInheritance (Wrapper Pristine pristine)

inductive Query where
  | comparison (rhs : Scalar)
  | prototype (ty : Text) (rhs : Option Scalar) (edit : Edit) (tag : Text)
  | inherited (n : Option Nat) (tag : Text)
  | call (n : Option Nat) (tag : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  wrapper : Wrapper
  query : Query
  deriving Repr, Lean.ToExpr

def compared (w : Wrapper) : Option Scalar → Prop
  | none => True
  | some s => Equal w s

theorem compares {w : Wrapper} {rhs : Option Scalar} :
    rhs.all Scalar.check = true ↔ compared w rhs := by
  cases rhs
  · exact ⟨fun _ => trivial,fun _ => rfl⟩
  · exact equality_iff

def check (p : Program) : Bool :=
  match p.query with
  | .comparison rhs => rhs.check
  | .prototype ty rhs _ tag =>
    decide (ty = Assignments.ascii "object" ∧ tag = label p.wrapper) && rhs.all Scalar.check
  | .inherited _ tag | .call _ tag => decide (tag = label p.wrapper)

def Verified (p : Program) : Prop :=
  let w := p.wrapper
  Pristine w ∧ match p.query with
  | .comparison rhs => Equal w rhs
  | .prototype ty rhs edit tag =>
    ty = Assignments.ascii "object" ∧ compared w rhs ∧ Resolved w edit ∧ tag = label w
  | .inherited n tag => NewReceiver w n ∧ tag = label w
  | .call n tag => Borrowed w n ∧ tag = label w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rcases p with ⟨w,q⟩
  refine ⟨pristine _,?_⟩
  cases q with
  | comparison => exact equality_iff.mp ok
  | prototype =>
    obtain ⟨same,yes⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ty,label⟩ := of_decide_eq_true same
    exact ⟨ty,compares.mp yes,resolved _ _,label⟩
  | inherited => exact ⟨fresh_receiver _ _,of_decide_eq_true ok⟩
  | call => exact ⟨borrowed _ _,of_decide_eq_true ok⟩

theorem checked_iff {p : Program} : check p = true ↔ Verified p := by
  refine ⟨verified,?_⟩
  rcases p with ⟨w,q⟩
  rintro ⟨_,ok⟩
  cases q with
  | comparison => exact equality_iff.mpr ok
  | prototype =>
    obtain ⟨ty,eq,_,label⟩ := ok
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ty,label⟩,compares.mpr eq⟩
  | inherited | call => exact decide_eq_true ok.2

end JsProof.Test262.WrapperTag
