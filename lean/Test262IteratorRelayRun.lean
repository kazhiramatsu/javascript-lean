import Test262IteratorRelayWrapper
import ObjectArrayJoinTrace

/-! Wrapper requests are sequenced on one heap. The final check
uses the stored elements of the log array in insertion order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelay
open Objects Values
open IteratorTrace (Memory)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open GeneratorMeta (V guarded)

def drive (s : State) (w : Handle) (h : Memory) : List Request → Option Memory
  | [] => some h
  | q :: qs => (perform s h w q).bind fun t => drive s w t qs

inductive Steps (s : State) (w : Handle) : Memory → List Request → Memory → Prop where
  | nil : Steps s w h [] h
  | cons : Performed s h w q t → Steps s w t qs u → Steps s w h (q::qs) u

theorem steps {s w h qs u} (ok : drive s w h qs = some u) : Steps s w h qs u := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    obtain ⟨t,ran,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (performed ran) (ih rest)

inductive Expected where
  | items (xs : List Text)
  | joined (sep text : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  mode : Mode
  initial : Nat
  calls : List Request
  expected : Expected
  deriving Repr, Lean.ToExpr

def usesCompare (p : Program) :=
  match p.expected with
  | .items _ => true
  | .joined .. => false

def strings : V → Option Text
  | .primitive (.text s) => some s
  | _ => none

def agree (xs : List V) : Expected → Bool
  | .items want => decide (xs = IteratorTrap.texts want)
  | .joined sep want => (xs.mapM strings).any (fun ss =>
      decide (ArrayJoin.render sep 0 [] ss = want) && decide (want.length ≤ 9007199254740991))

def Agrees (xs : List V) : Expected → Prop
  | .items want => xs = IteratorTrap.texts want
  | .joined sep want => ∃ ss, xs.mapM strings = some ss ∧ ArrayJoin.render sep 0 [] ss = want ∧
      want.length ≤ 9007199254740991

theorem agrees {xs expected} (ok : agree xs expected = true) : Agrees xs expected := by
  cases expected with
  | items want => rw [Agrees]; exact of_decide_eq_true ok
  | joined sep want =>
    rw [agree] at ok
    cases seen : xs.mapM strings with
    | none => rw [seen] at ok; cases ok
    | some ss =>
      rw [seen] at ok
      obtain ⟨same,bound⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨ss,seen,of_decide_eq_true same,of_decide_eq_true bound⟩

def compare (p : Program) : Option Unit := do
  let (s,h) ← setup p.mode p.initial
  let (w,t) ← convert s h
  let u ← drive s w t p.calls
  let xs ← IteratorStream.readArray u s.graph.relay.log
  guard (agree xs p.expected)

def check (p : Program) := (compare p).isSome

def Verified (p : Program) :=
  ∃ s h w t u xs, setup p.mode p.initial = some (s,h) ∧ Converted s h w t ∧
    Steps s w t p.calls u ∧ IteratorStream.readArray u s.graph.relay.log = some xs ∧
    Agrees xs p.expected

theorem verified {p} (ok : check p = true) : Verified p := by
  have ran : compare p = some () := by
    unfold check at ok
    cases seen : compare p with
    | none => rw [seen] at ok; cases ok
    | some v => cases v; rfl
  unfold compare at ran
  obtain ⟨⟨s,h⟩,first,rest⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨⟨w,t⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,run,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨xs,read,rest⟩ := Assign.bind_some_iff.mp rest
  exact ⟨s,h,w,t,u,xs,first,converted second,steps run,read,agrees (guarded rest)⟩

end JsProof.Test262.IteratorRelay
