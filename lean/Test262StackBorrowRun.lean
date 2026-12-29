import Test262StackBorrowDelete
import Test262StackBorrowRealm

/-!
The three source modes require different harnesses. Match every source-visible descriptor flag, tag, deletion boolean, own-property query and non-rendered value with its provenance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackBorrow
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

open StackData (One Spec Round installed)

inductive Mode where
  | cross | delete | assign
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | cross (s : Text) (before : Bool) (a b : One) (tag x y : Text)
  | delete (s : Text) (a b : Bool) (tag v : Text) (c : Bool) (seen : Text) (d e : Bool)
      (inherited direct : Text)
  | assign (plain : One) (s tag v seen top : Text)
  deriving Repr, Lean.ToExpr

def Runs : Program → Prop
  | .cross s _ a b _ x y => StackAccess.Visible .set ∧ Across s a.value b.value x y
  | .delete s _ _ _ v .. => StackAccess.Visible .get ∧ StackAccess.Visible .set ∧
      ∃ t, Loop (.delete s v) start group t ∧ Frame t
  | .assign p s _ v _ top => StackAccess.Visible .get ∧
      Assign afterPlain start.nodes.length (text p.value)
        (.normal (),installed afterPlain start.nodes.length fake p.value) ∧
      Round afterPlain start.nodes.length fake p.value ∧
      ∃ t, Loop (.assign s v) afterPlain group t ∧ Assign t home (text top) (.typeError,t)

theorem runs (p : Program) : Runs p := by
  cases p with
  | cross s _ a b _ x y => exact ⟨StackAccess.visible _,across _ _ _ _ _⟩
  | delete s _ _ _ v => exact ⟨StackAccess.visible _,StackAccess.visible _,
      throughout (.delete s v) group initial⟩
  | assign p s _ v _ top =>
    obtain ⟨ready,accepted,cycle⟩ := writesPlain p.value
    obtain ⟨t,loop,ok⟩ := throughout (.assign s v) group ready
    exact ⟨StackAccess.visible _,accepted,cycle,t,loop,homeFailure ok top⟩

def Tests (m : Mode) : Program → Prop
  | .cross _ before a b tag .. => m = .cross ∧ before = false ∧
      a.expected = Spec.fresh a.value ∧ b.expected = Spec.fresh b.value ∧ tag = ascii "function"
  | .delete _ a b tag v c seen d e inherited direct => m = .delete ∧ a = true ∧ b = false ∧
      tag = ascii "string" ∧ c = true ∧ seen = v ∧ d = true ∧ e = false ∧
      inherited = ascii "string" ∧ direct = ascii "string"
  | .assign p _ tag v seen _ => m = .assign ∧ p.expected = Spec.fresh p.value ∧
      tag = ascii "string" ∧ seen = v

def approved (m : Mode) : Program → Bool
  | .cross _ before a b tag .. => decide (m = .cross ∧ before = false ∧
      a.expected = Spec.fresh a.value ∧ b.expected = Spec.fresh b.value ∧ tag = ascii "function")
  | .delete _ a b tag v c seen d e inherited direct => decide (m = .delete ∧ a = true ∧ b = false ∧
      tag = ascii "string" ∧ c = true ∧ seen = v ∧ d = true ∧ e = false ∧
      inherited = ascii "string" ∧ direct = ascii "string")
  | .assign p _ tag v seen _ => decide (m = .assign ∧ p.expected = Spec.fresh p.value ∧
      tag = ascii "string" ∧ seen = v)

def Observed (m : Mode) (p : Program) := Runs p ∧ Tests m p

theorem approved_iff : approved m p = true ↔ Observed m p := by
  have test : approved m p = true ↔ Tests m p := by cases p <;> exact decide_eq_true_iff
  exact ⟨fun ok => ⟨runs p,test.mp ok⟩,fun ok => test.mpr ok.2⟩

end JsProof.Test262.StackBorrow
