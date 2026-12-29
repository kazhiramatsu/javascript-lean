import Test262AtomicBatch
import Test262AtomicSuspendQueue

/-!
A synchronous timeout may remove any one unnotified agent. Keep all surviving entries in FIFO order, independently of their registration and timeout order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

inductive Unique : List Nat → Prop where
  | nil : Unique []
  | cons : x ∉ xs → Unique xs → Unique (x::xs)

theorem transfer_mem (same : List.Perm xs ys) (member : x ∈ xs) : x ∈ ys := by
  induction same with
  | nil => cases member
  | cons y _ ih =>
    cases member with
    | head => exact .head _
    | tail _ m => exact .tail _ (ih m)
  | swap =>
    cases member with
    | head => exact .tail _ (.head _)
    | tail _ m =>
      cases m with
      | head => exact .head _
      | tail _ next => exact .tail _ (.tail _ next)
  | trans _ _ left right => exact right (left member)

theorem Unique.reorder (ok : Unique xs) (same : List.Perm xs ys) : Unique ys := by
  induction same with
  | nil => exact .nil
  | cons x perm ih =>
    cases ok with
    | cons first tail => exact .cons (fun h => first (transfer_mem perm.symm h)) (ih tail)
  | swap x y xs =>
    cases ok with
    | cons fresh earlier =>
      cases earlier with
      | cons other tail =>
        refine .cons ?_ (.cons (fun h => fresh (.tail _ h)) tail)
        intro seen
        cases seen with
        | head => exact fresh (.head _)
        | tail _ later => exact other later
  | trans _ _ first second => exact second (first ok)

theorem Unique.separate (ok : Unique (xs ++ ys)) (member : who ∈ xs) : who ∉ ys := by
  induction xs with
  | nil => cases member
  | cons i xs ih =>
    cases ok with
    | cons absent tail =>
      cases member with
      | head => exact fun h => absent (List.mem_append_right _ h)
      | tail _ h => exact ih tail h

theorem Unique.blocking (ok : Unique (xs ++ ys)) (member : who ∈ xs) :
    Waiter.blocking (who+1) ∉ ys.map held := by
  have absent := ok.separate member
  clear ok
  induction ys with
  | nil => intro h; cases h
  | cons x ys ih =>
    intro h
    cases h with
    | head => exact absent (.head _)
    | tail _ more => exact ih (fun found => absent (.tail _ found)) more

def put (s : State S) (key : Nat) (q : List Nat) : State S :=
  {s with waiting := fun other => if other = key then q.map held else s.waiting other}

/-- While a section is held the only independent movements allowed are
    registration at the tail and removal of the owner's entry on timeout. -/
inductive Interval : List Nat → List Nat → List Nat → List Nat → Prop where
  | idle : Interval q [] q []
  | arrive : Interval (q ++ [i]) new finalQ expired → Interval q (i::new) finalQ expired
  | expire : i ∉ left → Interval (left ++ right) new finalQ expired →
      Interval (left ++ i::right) new finalQ (i::expired)

theorem Interval.balance (ok : Interval q new finalQ expired) :
    (q ++ new).Perm (expired ++ finalQ) := by
  induction ok with
  | idle => rw [List.append_nil,List.nil_append]
  | arrive _ ih => rw [List.append_assoc] at ih; exact ih
  | expire _ _ ih =>
    rw [List.append_assoc] at ih
    rw [List.append_assoc,List.cons_append,List.cons_append]
    exact List.perm_middle.trans (.cons _ ih)

theorem Interval.register (q ids : List Nat) : Interval q ids (q ++ ids) [] := by
  induction ids generalizing q with
  | nil => rw [List.append_nil]; exact .idle
  | cons x xs ih =>
    have step := ih (q ++ [x])
    rw [List.append_assoc] at step
    exact .arrive step

theorem Interval.empty (q : List Nat) : Interval q [] [] q := by
  induction q with
  | nil => exact .idle
  | cons x xs ih => exact .expire (left := []) (fun h => by cases h) ih

theorem removed (other : i ∉ left) (right : List Nat) :
    AtomicSuspend.remove (i+1) ((left ++ i::right).map held) =
      some ((left ++ right).map held) := by
  induction left with
  | nil =>
    rw [List.nil_append,List.nil_append,List.map_cons,AtomicSuspend.remove,ite_eq_left (show held i = Waiter.blocking (i+1) from rfl)]
  | cons x xs ih =>
    have ne : held x ≠ Waiter.blocking (i+1) := by
      intro h
      have same := Nat.succ.inj (Waiter.blocking.inj h)
      subst x
      exact other (.head _)
    rw [List.cons_append,List.cons_append,List.map_cons,List.map_cons,
      AtomicSuspend.remove,ite_eq_right ne]
    exact repack (ih (fun found => other (.tail _ found))) rfl

theorem times_out (other : i ∉ left) (right : List Nat) :
    resume2023 (i+1) ⟨(left ++ i::right).map held,notified⟩ false =
      some (timed,(left ++ right).map held) :=
  repack (removed other right) rfl

end JsProof.Test262.AtomicTimeout
