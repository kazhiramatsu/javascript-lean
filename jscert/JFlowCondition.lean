import JFlowCallLift

/-!
A condition can return a BigInt or a Boolean and can throw. Each
comparison evaluates both operands in order until a failure. Its
mathematical relation is tied to the actual binary operation on BigInts.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Condition
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
variable {m : Module} {keys : List String} {a b : Flow.Expr} {op : Binary}
  {rel : Int → Int → Bool}

structure Test (m : Module) (keys : List String) (e : Flow.Expr) where
  compute : InputsByName → Comma.Result
  needs : Contracts → Heap → InputsByName → Prop
  covered : ∀ {cs}, Permitted m cs → ∀ h input, needs cs h input
  runs : ∀ {cs s input}, needs cs s.heap input → Local m s keys input →
    Runs (guarded m cs) (eval m e) s (Comma.reply (compute input)) s
  required : ∀ {cs s input out t}, Local m s keys input →
    Runs (guarded m cs) (eval m e) s out t → needs cs s.heap input

def use (source : Answer) (k : Int → Comma.Result) : Comma.Result :=
  match source with
  | .ok x => k x
  | .error e => .error e

def integer (x : Calculation m keys a) : Test m keys a where
  compute f := use (x.compute f) fun i => .ok (big i)
  needs := x.needs
  covered := x.covered
  runs := by
    intro cs s f permit frame
    have run := x.runs permit frame
    cases h : x.compute f <;> rw [h] at run <;> exact run
  required := x.required

def literal (b : Bool) : Test m keys (.lit (flag b)) where
  compute _ := .ok (flag b)
  needs _ _ _ := True
  covered := by intro _ _ _ _; trivial
  runs := by intro _ _ _ _ _; rw [eval,evaluate]; exact .done
  required := by intro _ _ _ _ _ _ _; trivial

inductive Comparison : Binary → (Int → Int → Bool) → Prop where
  | eq : Comparison .eq (fun x y => decide (x = y))
  | ne : Comparison .ne (fun x y => !decide (x = y))
  | lt : Comparison .lt (fun x y => decide (x < y))
  | le : Comparison .le (fun x y => decide (x ≤ y))
  | gt : Comparison .gt (fun x y => decide (y < x))
  | ge : Comparison .ge (fun x y => decide (y ≤ x))
  | loose (inv : Bool) : Comparison (.loose inv) (fun x y => decide (x = y) != inv)

theorem Comparison.eager (kind : Comparison op rel) (v : Val) :
    shortCircuit op v = none := by cases kind <;> rfl

theorem Comparison.value (kind : Comparison op rel) (x y : Int) :
    primitiveBinary op (big x) (big y) = some (.ok (flag (rel x y))) := by
  cases kind <;> rfl

def comparison (kind : Comparison op rel) (l : Calculation m keys a) (r : Calculation m keys b) :
    Test m keys (.binary op a b) where
  compute f := use (l.compute f) fun x => use (r.compute f) fun y => .ok (flag (rel x y))
  needs cs h f := l.needs cs h f ∧ after (l.compute f) (fun _ => r.needs cs h f)
  covered := by
    intro cs gate h f
    exact ⟨l.covered gate _ _,after_iff.mpr (fun _ _ => r.covered gate _ _)⟩
  runs := by
    intro cs s f permit frame
    have one := l.runs permit.1 frame
    rw [eval,evaluate,Runs.force_bind_iff]
    cases first : l.compute f with
    | error err =>
      rw [first] at one
      exact Application.stop one
    | ok x =>
      rw [first] at one
      apply one.thenDo
      rw [Flow.combine,kind.eager]
      have two := r.runs (after_iff.mp permit.2 x first) frame
      cases second : r.compute f with
      | error err =>
        rw [second] at two
        exact Application.stop two
      | ok y =>
        rw [second] at two
        apply two.thenDo
        rw [SourceConversion.binaryOp,kind.value]
        exact .done
  required := by
    intro cs s f out t frame run
    rw [eval,evaluate,Runs.force_bind_iff] at run
    obtain ⟨_,_,one⟩ := Application.prefix_run run
    have gate := l.required frame one
    refine ⟨gate,after_iff.mpr ?_⟩
    intro x hit
    have first := l.runs gate frame
    rw [hit] at first
    have next := (Application.next_iff first).mp run
    rw [Flow.combine,kind.eager] at next
    obtain ⟨_,_,second⟩ := Application.prefix_run next
    exact r.required frame second

end JsProof.JSCert.FlowBridge.Condition
