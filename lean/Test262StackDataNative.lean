import Test262StackDataLiteral
import Test262StackAccessObserve

/-!
The whole constructor loop evolves a single heap. Compare the observed values, all descriptor flags and the predicted success or TypeError for each write, even when the same source calls the setter twice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackData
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

structure Change where
  message : Text
  initial : Spec
  value : Text
  expected : Spec
  deriving Repr, Lean.ToExpr

def Change.Matches (a : Change) (w : Bool) :=
  a.initial.write = w ∧ a.expected = a.initial.replaced a.value

def Change.accepts (a : Change) (w : Bool) :=
  decide (a.initial.write = w ∧ a.expected = a.initial.replaced a.value)

theorem Change.accepts_iff (a : Change) (w : Bool) : a.accepts w = true ↔ a.Matches w :=
  decide_eq_true_iff

inductive Test where
  | create (s seen : Text) (op : One)
  | update (a : Change)
  | blocked (a b : Change)
  deriving Repr, Lean.ToExpr

inductive Action : Test → Family → Store → Store → Prop where
  | create : Made h f s i t → Round t i (object f s) op.value →
      Action (.create s seen op) f h t
  | update : Existing f a.message a.initial false a.value h t → Action (.update a) f h t
  | blocked : Existing f a.message a.initial false a.value h u →
      Existing f b.message b.initial true b.value u t → Action (.blocked a b) f h t

inductive Loop (x : Test) : Store → List Family → Store → Prop where
  | done : Loop x h [] h
  | step : Action x f h u → Loop x u fs t → Loop x h (f::fs) t

theorem action (x : Test) (f : Family) (ready : Frame h) :
    ∃ t, Action x f h t ∧ Frame t := by
  cases x with
  | create s seen op =>
    have made := make ready f s
    exact ⟨_,.create made (trip made.node (distinct_home ready.size) rfl rfl
      (basic made.frame ready.size f) op.value),made.frame⟩
  | update a =>
    obtain ⟨t,r,ok⟩ := existing ready f a.message a.initial false a.value
    exact ⟨_,.update r,ok⟩
  | blocked a b =>
    obtain ⟨u,r,ok⟩ := existing ready f a.message a.initial false a.value
    obtain ⟨t,s,after⟩ := existing ok f b.message b.initial true b.value
    exact ⟨_,.blocked r s,after⟩

theorem across (x : Test) (fs : List Family) (ready : Frame h) :
    ∃ t, Loop x h fs t ∧ Frame t := by
  induction fs generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons f fs ih =>
    obtain ⟨u,first,ok⟩ := action x f ready
    obtain ⟨t,rest,last⟩ := ih ok
    exact ⟨_,.step first rest,last⟩

def Test.Matches : Test → Prop
  | .create _ seen op => seen = op.value ∧ op.expected = Spec.fresh op.value
  | .update a => a.Matches true
  | .blocked a b => a.Matches false ∧ b.Matches false

def Test.accepts : Test → Bool
  | .create _ seen op => decide (seen = op.value ∧ op.expected = Spec.fresh op.value)
  | .update a => a.accepts true
  | .blocked a b => a.accepts false && b.accepts false

theorem Test.accepts_iff (x : Test) : x.accepts = true ↔ x.Matches := by
  cases x with
  | create => exact decide_eq_true_iff
  | update a => exact a.accepts_iff true
  | blocked a b => rw [accepts,Matches,Bool.and_eq_true,a.accepts_iff,b.accepts_iff]

inductive Program where
  | native (x : Test)
  | other (xs : List Request)
  deriving Repr, Lean.ToExpr

def approved (helper : Bool) : Program → Bool
  | .native x => helper && x.accepts
  | .other xs => !helper && matchesAll xs

def Observed (helper : Bool) (p : Program) := StackAccess.Visible .set ∧
  match p with
  | .native x => helper = true ∧ x.Matches ∧ ∃ t, Loop x start group t ∧ Frame t
  | .other xs => helper = false ∧ Matches xs ∧ ∃ t, Sequence start xs t ∧ Frame t

theorem approved_iff : approved helper p = true ↔ Observed helper p := by
  cases p with
  | native x =>
    constructor
    · intro ok
      obtain ⟨h,m⟩ := Bool.and_eq_true _ _ |>.mp ok
      exact ⟨StackAccess.visible _,h,x.accepts_iff.mp m,across x group initial⟩
    · rintro ⟨_,h,m,_⟩
      exact Bool.and_eq_true _ _ |>.mpr ⟨h,x.accepts_iff.mpr m⟩
  | other xs =>
    have ne : (!helper) = true ↔ helper = false := by cases helper <;> decide
    rw [approved,Bool.and_eq_true,ne,matches_iff]
    exact ⟨fun ok => ⟨StackAccess.visible _,ok.1,ok.2,sequence initial xs⟩,
      fun ok => ⟨ok.2.1,ok.2.2.1⟩⟩

end JsProof.Test262.StackData
