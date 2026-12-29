import Test262StackGuardCapture
import Test262StackAccessObserve

/-!
Seven constructors iterate through one heap. Missing arguments default to undefined. The eleven non-string rows are checked universally over object identities, regardless of hooks, wrappers and coercion bodies. Both Symbol and BigInt are present. Plain-object integrity tests follow the native error loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGuard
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

def bad (unitList : Bool) (arr obj coercible wrapper : ObjectId) : List (List V) :=
  if unitList then [[.undef],[.primitive .null],[.primitive (.flag true)],
    [.primitive (.flag false)],[.primitive (.number (.ofNat 1))],[.object obj],
    [.object arr],[.object coercible],[.object wrapper],[.symbol 0],[.primitive (.big 0)]]
  else [[]]

theorem notString (hit : args ∈ bad u a b c d) (s : Text) : args.headD .undef ≠ text s := by
  cases u <;> simp only [bad,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil] at hit
  · rcases hit with rfl|no
    · intro h; cases h
    · cases no
  · rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|no
    all_goals first | cases no | intro h; cases h

inductive Batch (call : Hooks) (i : ObjectId) (h : Store) : List (List V) → Nat → Prop where
  | halt : Batch call i h [] 0
  | more : setStack call h home (.object i) (args.headD .undef) = some (.typeError,h) →
      Batch call i h rest n → Batch call i h (args::rest) (n+1)

theorem rejects (call : Hooks) (i : ObjectId) (h : Store) (xs : List (List V))
    (badValue : ∀ args ∈ xs, ∀ s, args.headD .undef ≠ text s) :
    Batch call i h xs xs.length := by
  induction xs with
  | nil => exact .halt
  | cons x xs ih =>
    exact .more (StackAccess.no_coercion call h (badValue x (.head _)) _)
      (ih (fun y hit => badValue y (.tail _ hit)))

theorem invalid (call : Hooks) (i : ObjectId) (h : Store) (u : Bool) (a b c d : ObjectId) :
    Batch call i h (bad u a b c d) (if u then 11 else 1) := by
  have ok := rejects call i h (bad u a b c d) (fun _ hit => notString hit)
  cases u <;> exact ok

inductive Test where
  | badInput (all : Bool) (s : Text)
  | levels (s v : Text)
  | setter (a v b w : Text)
  deriving Repr, Lean.ToExpr

def Test.Ready (x : Test) (h : Store) : Prop :=
  match x with
  | .setter .. => ∃ previous, Scope h previous
  | _ => Frame h

def Test.first : Test → Store
  | .setter .. => opened
  | _ => start

inductive Step : Test → Store → Family → Store → Prop where
  | fail : Made h f s i u →
      (∀ call a b c d, Batch call i u (bad multi a b c d) (if multi then 11 else 1)) →
      Step (.badInput multi s) h f u
  | deny : Levels (some (f,s)) v h changes t → Step (.levels s v) h f t
  | write : Recorded h f a v u → NoSetter u f b w t → Scope t (text v) →
      Step (.setter a v b w) h f t

inductive Loop (x : Test) : Store → List Family → Store → Prop where
  | done : Loop x h [] h
  | step : Step x h f u → Loop x u fs t → Loop x h (f::fs) t

theorem single (x : Test) (ready : x.Ready h) (f : Family) :
    ∃ t, Step x h f t ∧ x.Ready t := by
  cases x with
  | badInput multi s =>
    have made := make ready f s
    exact ⟨_,.fail made (fun call => invalid call _ _ multi),made.frame⟩
  | levels s v =>
    obtain ⟨t,l,ok⟩ := restrictAll ready (some (f,s)) v changes
    exact ⟨t,.deny l,ok⟩
  | setter a v b w =>
    obtain ⟨_,old⟩ := ready
    obtain ⟨u,first,bound⟩ := record old f a v
    obtain ⟨t,second,saved⟩ := denied bound f b w
    exact ⟨_,.write first second saved,_,saved⟩

theorem across (x : Test) (fs : List Family) (ready : x.Ready h) :
    ∃ t, Loop x h fs t ∧ x.Ready t := by
  induction fs generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons f fs ih =>
    obtain ⟨u,first,ok⟩ := single x ready f
    obtain ⟨t,rest,last⟩ := ih ok
    exact ⟨_,.step first rest,last⟩

inductive Program where
  | badInput (all : Bool) (s : Text)
  | integrity (s v w : Text) (before after : Bool)
  | own (a v expected b w : Text)
  deriving Repr, Lean.ToExpr

def Program.code : Program → Test
  | .badInput all s => .badInput all s
  | .integrity s v .. => .levels s v
  | .own a v _ b w => .setter a v b w

def Program.finished (p : Program) (h : Store) : Prop :=
  match p with
  | .integrity _ _ w .. => ∃ t, Levels none w h changes t ∧ Frame t
  | _ => p.code.Ready h

def Runs (p : Program) : Prop := ∃ h, Loop p.code p.code.first group h ∧ p.finished h

theorem runs (p : Program) : Runs p := by
  have ready : p.code.Ready p.code.first := by
    cases p with
    | own => exact ⟨_,beginScope⟩
    | _ => exact initial
  obtain ⟨h,trace,ok⟩ := across p.code group ready
  refine ⟨_,trace,?_⟩
  cases p with
  | integrity s v w => exact restrictAll ok none w changes
  | _ => exact ok

def approved (helper : Bool) (p : Program) : Bool := helper && match p with
  | .badInput .. => true
  | .integrity _ _ _ a b => decide (a = false ∧ b = false)
  | .own _ v e .. => decide (v = e)

def Observed (helper : Bool) (p : Program) := helper = true ∧ StackAccess.Visible .set ∧ Runs p ∧
  match p with
  | .badInput .. => True
  | .integrity _ _ _ a b => a = false ∧ b = false
  | .own _ v e .. => v = e

theorem approved_iff : approved helper p = true ↔ Observed helper p := by
  unfold approved Observed
  rw [Bool.and_eq_true]
  have vis := StackAccess.visible .set
  have trace := runs p
  cases p <;> simp only [decide_eq_true_eq,vis,trace,true_and,eq_self]

end JsProof.Test262.StackGuard
