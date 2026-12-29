import Test262AtomicSuspendConversion

/-!
An arbitrarily long sequence of finite, unnotified matching waits restores its input wait list after every return under the 2023 rules. The 2025 comparison stops at the first synchronous return.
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

structure Evaluated where
  atom : Atom
  calls : Log
  deriving Repr, DecidableEq

def evaluate (env : Bindings) : List Arg → Option (List Evaluated)
  | [] => some []
  | x::xs => do
    let (a,log) ← convert env x
    let tail ← evaluate env xs
    pure (⟨a,log⟩::tail)

inductive Evaluates (env : Bindings) : List Arg → List Evaluated → Prop where
  | nil : Evaluates env [] []
  | cons : Coerced env arg a log → Evaluates env xs ys →
    Evaluates env (arg::xs) (⟨a,log⟩::ys)

theorem evaluate_iff : evaluate env xs = some ys ↔ Evaluates env xs ys := by
  constructor
  · intro ok
    induction xs generalizing ys with
    | nil => cases ok; exact .nil
    | cons arg xs ih =>
      obtain ⟨⟨a,log⟩,head,tail⟩ := unpack ok
      obtain ⟨more,rest,done⟩ := unpack tail
      cases done
      exact .cons (convert_iff.mp head) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons c _ ih => exact repack c.binding (repack ih rfl)

theorem Evaluates.unique (first : Evaluates env xs ys) (other : Evaluates env xs zs) :
    ys = zs := Option.some.inj ((evaluate_iff.mpr first).symm.trans (evaluate_iff.mpr other))

theorem Evaluates.size (ok : Evaluates env xs ys) : ys.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def messages (ys : List Evaluated) : List Text := ys.map fun _ => timed

inductive Waits (agent : Nat) :
    List Waiter → List Evaluated → List Text → List Waiter → Prop where
  | nil : Waits agent q [] [] q
  | cons : finish2023 agent q 0 0 y.atom.delay = some (answer,u) →
    Waits agent u ys answers t → Waits agent q (y::ys) (answer::answers) t

theorem waited (ys : List Evaluated) (fresh : Waiter.blocking agent ∉ q) :
    Waits agent q ys (messages ys) q := by
  induction ys with
  | nil => exact .nil
  | cons y _ ih =>
    refine .cons ?_ ih
    rw [finish2023,ite_eq_left rfl]
    exact expiration fresh

theorem Waits.unique (a : Waits owner q xs messages1 t) (b : Waits owner q xs messages2 u) :
    messages1 = messages2 ∧ t = u := by
  induction a generalizing messages2 u with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | cons one _ ih =>
    cases b with
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (one.symm.trans other))
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Waits.original (ok : Waits owner q xs answers t) (fresh : Waiter.blocking owner ∉ q) :
    answers = messages xs ∧ t = q := ok.unique (waited xs fresh)

theorem Waits.zero (ok : Waits owner [] xs answers t) (s : AtomicNotify.State S)
    (initially : s.waiting k = []) (c : Count) :
    t = [] ∧
    (AtomicNotify.notify caller k c s).1 = 0 ∧
    (AtomicNotify.notify caller k c s).2.events = s.events ∧
    ∀ j, (AtomicNotify.notify caller k c s).2.waiting j = s.waiting j := by
  obtain ⟨count,_,events,other⟩ := AtomicNotify.vacant caller k c s initially
  exact ⟨(ok.original (fun h => by cases h)).2,count,events,other⟩

theorem Waits.first (ok : Waits owner q xs answers t) (nonempty : xs ≠ [])
    (fresh : Waiter.blocking owner ∉ q) :
    ∃ y ys rest, xs = y::ys ∧ answers = timed::rest ∧
      finish2023 owner q 0 0 y.atom.delay = some (timed,q) ∧
      syncTail2025 (admit owner q) = (notified,q ++ [.blocking owner]) ∧
      timed ≠ (syncTail2025 (admit owner q)).1 := by
  have eq := (ok.original fresh).1
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons y ys =>
    refine ⟨y,ys,messages ys,rfl,eq,?_,rfl,(editionGap fresh).2.2.1⟩
    rw [finish2023,ite_eq_left rfl]
    exact expiration fresh

end JsProof.Test262.AtomicSuspend
