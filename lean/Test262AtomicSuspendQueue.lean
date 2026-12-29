import Test262AtomicAgent
import ObjectExoticPrimitive
import Test262Reflexivity

/-!
ECMA-262 2023 §25.4.12 steps 15–23 on a finite wait with no notifier. The 2025 comparison exposes only the specified record initialization and synchronous return expression. It introduces no timeout mutation and makes no claim about a subsequent call in an unresolved record state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSuspend
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Notice Steps initial Finished)
open AtomicImmediate (Delay clamp Receiver)

def timed := ascii "timed-out"
def notified := ascii "ok"
def mismatch := ascii "not-equal"

inductive Finite where
  | zero | one
  deriving Lean.ToExpr, Repr, DecidableEq

def Finite.clamped : Finite → Delay
  | .zero => .zero
  | .one => .positive (.ofNat 1)

/-- The active record stores the result from DoWait step 27. The
ES2023 path instead consumes the notification bit from SuspendAgent. -/
structure Parked where
  waiters : List Waiter
  result : Text
  deriving Repr, DecidableEq

def admit (a : Nat) (q : List Waiter) : Parked :=
  ⟨q ++ [.blocking a],notified⟩

def remove (a : Nat) : List Waiter → Option (List Waiter)
  | [] => none
  | x::xs => if x = .blocking a then some xs else do
    let ys ← remove a xs
    pure (x::ys)

theorem removeOwn (a : Nat) (q : List Waiter) (fresh : Waiter.blocking a ∉ q) :
    remove a (admit a q).waiters = some q := by
  change remove a (q ++ [.blocking a]) = some q
  induction q with
  | nil =>
    change remove a [.blocking a] = _
    rw [remove,ite_eq_left rfl]
  | cons x xs ih =>
    have other : x ≠ .blocking a := fun eq => fresh (eq ▸ List.Mem.head _)
    have tail : Waiter.blocking a ∉ xs := fun h => fresh (.tail _ h)
    rw [List.cons_append,remove,ite_eq_right other]
    exact repack (ih tail) rfl

def resume2023 (a : Nat) (record : Parked) (signalled : Bool) :
    Option (Text × List Waiter) := do
  if signalled then
    guard (Waiter.blocking a ∉ record.waiters)
    pure (notified,record.waiters)
  else
    let kept ← remove a record.waiters
    pure (timed,kept)

def syncTail2025 (record : Parked) := (record.result,record.waiters)

theorem expiration {a : Nat} {q : List Waiter} (fresh : Waiter.blocking a ∉ q) :
    resume2023 a (admit a q) false = some (timed,q) := by
  change (do
    let kept ← remove a (admit a q).waiters
    pure (timed,kept)) = some (timed,q)
  exact repack (removeOwn a q fresh) rfl

theorem wake {a : Nat} {r : Parked} (removed : Waiter.blocking a ∉ r.waiters) :
    resume2023 a r true = some (notified,r.waiters) := by
  rw [resume2023]
  have g : guard (Waiter.blocking a ∉ r.waiters) = some () := by
    rw [guard,ite_eq_left removed]
    rfl
  exact repack g rfl

/-- A literal execution of the listed 2025 synchronous tail only.
The antecedent excludes an unlisted timeout mutation or notification. -/
theorem editionGap {a : Nat} {q : List Waiter} (fresh : Waiter.blocking a ∉ q) :
    resume2023 a (admit a q) false = some (timed,q) ∧
    syncTail2025 (admit a q) = (notified,q ++ [.blocking a]) ∧
    timed ≠ notified ∧ Waiter.blocking a ∈ (syncTail2025 (admit a q)).2 :=
  ⟨expiration fresh,rfl,by decide,List.mem_append_right q (.head _)⟩

def finish2023 (a : Nat) (q : List Waiter) (x y : Int) (_ : Finite) :=
  if x = y then resume2023 a (admit a q) false else some (mismatch,q)

theorem noNotify (d : Finite) (x y : Int) (fresh : Waiter.blocking a ∉ q) :
    finish2023 a q x y d = some ((if x = y then timed else mismatch),q) := by
  rw [finish2023]
  split
  · exact expiration fresh
  · rfl

theorem cannotNotify (d : Finite) (x : Int) (s : AtomicNotify.State S)
    (empty : s.waiting key = []) (limit : Count) :
    finish2023 a (s.waiting key) x x d = some (timed,[]) ∧
    (AtomicNotify.notify caller key limit s).1 = 0 ∧
    (AtomicNotify.notify caller key limit s).2.events = s.events ∧
    ∀ j, (AtomicNotify.notify caller key limit s).2.waiting j = s.waiting j := by
  obtain ⟨count,_,signals,kept⟩ := AtomicNotify.vacant caller key limit s empty
  refine ⟨?_,count,signals,kept⟩
  rw [empty,finish2023,ite_eq_left rfl]
  exact expiration (fun h => by cases h)

end JsProof.Test262.AtomicSuspend
