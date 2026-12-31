import Test262ArgumentIsolationCalls

/-! On dense expected literals the Test262 compareArray contract is length equality followed by SameValue at every index. The actual operand must be the argument object returned by this invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

inductive Expected where
  | single (x : Atom)
  | sequence (xs : List Atom)
  deriving Lean.ToExpr

def cells (m : Frame) : Nat → List Atom → Bool
  | _,[] => true
  | i,x::xs => equalsAt m (Assign.indexKey i) x.value && cells m (i+1) xs

inductive Compared (m : Frame) : Nat → List Atom → Prop
  | done {i} : Compared m i []
  | next {i x xs} : ReadEqual m (Assign.indexKey i) x.value →
      Compared m (i+1) xs → Compared m i (x::xs)

theorem compared {m i xs} (ok : cells m i xs = true) : Compared m i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (equal_at a) (ih b)

def compare (v : V) (m : Frame) : Expected → Bool
  | .single x => same v x.value
  | .sequence xs =>
    decide (v = .object m.id) && (equalsAt m (key "length") (num xs.length) && cells m 0 xs)

inductive Observed (v : V) (m : Frame) : Expected → Prop
  | sameValue {x} : v = x.value → Observed v m (.single x)
  | compareArray {xs} : v = .object m.id → ReadEqual m (key "length") (num xs.length) →
      Compared m 0 xs → Observed v m (.sequence xs)

theorem observed {v m want} (ok : compare v m want = true) : Observed v m want := by
  cases want with
  | single x => exact .sameValue ((Properties.same_iff _ _).mp ok)
  | sequence xs =>
    obtain ⟨id,h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨length,values⟩ := Bool.and_eq_true_iff.mp h
    exact .compareArray (of_decide_eq_true id) (equal_at length) (compared values)

structure Assertion where
  actuals : List Atom
  expected : Expected
  deriving Lean.ToExpr

def examine (f : Routine) (a : Assertion) : Option (List Text) := do
  let (ss,v,m) ← apply f a.actuals
  guard (compare v m a.expected)
  return ss

def Checked (f : Routine) (a : Assertion) (ss : List Text) :=
  ∃ v m, Applied f a.actuals ss v m ∧ Observed v m a.expected

theorem checked {f a ss} (ok : examine f a = some ss) : Checked f a ss := by
  unfold examine at ok
  obtain ⟨⟨raw,v,m⟩,h,r⟩ := unpack ok
  obtain ⟨_,g,r⟩ := unpack r
  cases r
  exact ⟨v,m,applied h,observed (ScopeEval.allowed g)⟩

end JsProof.Test262.ArgumentIsolation
