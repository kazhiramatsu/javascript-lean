import Test262ArraySortAbortSyntax
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Callback bodies are executed only for defined pairs. A supplied
schedule need not be an engine's exact order. The results apply to
every order with enough effective calls. Counters advance by actual
binary64 addition. A missing order can never prove a host obligation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (Invocation issue)
open Compound.ArithmeticNumber (sum)

inductive Body where
  | direct | first | third
  deriving DecidableEq, Repr

def Body.before : Body → Nat
  | .third => 2
  | _ => 0

def Body.final : Body → Number
  | .direct => .ofNat 0
  | .first => .ofNat 1
  | .third => .ofNat 3

def difference (x y : V) : Option Number := do
  let .primitive (.number a) := x | none
  let .primitive (.number b) := y | none
  sum b a.negate

inductive Reply where
  | next (n result : Number)
  | raise (n : Number)

def Body.eval (b : Body) (n : Number) (c : Invocation) : Option Reply := do
  let [x,y] := c.args | none
  match b with
  | .direct => return .raise n
  | .first =>
    let z ← sum n (.ofNat 1)
    if z.strictEqual (.ofNat 1) then return .raise z
    none
  | .third =>
    let z ← sum n (.ofNat 1)
    if z.strictEqual (.ofNat 3) then return .raise z
    return .next z (← difference x y)

inductive Invoked (b : Body) : Number → List Query → List Invocation → Number → Prop where
  | last : b.eval n (issue q) = some (.raise final) →
      Invoked b n (q::qs) [issue q] final
  | more : b.eval n (issue q) = some (.next m x) →
      Invoked b m qs calls final → Invoked b n (q::qs) (issue q::calls) final

def numeric (xs : List V) : Bool :=
  xs.all fun x => xs.all fun y =>
    decide (x = .undef) || decide (y = .undef) || (difference x y).isSome

def Tame (xs : List V) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ .undef → y ≠ .undef → ∃ z, difference x y = some z

theorem tame {xs : List V} (ok : numeric xs = true) : Tame xs := by
  rw [numeric,Values.checked_all] at ok
  intro x a y b ax by'
  have row := ok x a
  rw [Values.checked_all] at row
  have cell := row y b
  rw [decide_eq_false ax,decide_eq_false by'] at cell
  cases eq : difference x y with
  | none => rw [eq] at cell;cases cell
  | some z => exact ⟨_,rfl⟩

def hasItem : List V → Bool
  | [] => false
  | x::xs => if x = .undef then hasItem xs else true

theorem hasItem_ok {xs : List V} (ok : hasItem xs = true) : ∃ x ∈ xs, x ≠ .undef := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    by_cases eq : x = .undef
    · rw [hasItem,ite_eq_left eq] at ok
      obtain ⟨y,visible,plain⟩ := ih ok
      exact ⟨y,.tail _ visible,plain⟩
    · exact ⟨x,.head _,eq⟩

def Body.ready (b : Body) (xs : List V) :=
  hasItem xs && (if b = .third then numeric xs else true)

def Body.Scheduled (b : Body) (xs : List V) : Prop :=
  (∃ qs, Large (b.before+1) xs qs) ∧
  (∀ qs, (trace (b.before+1) qs).completion = .testError ↔
    b.before+1 ≤ (active qs).length) ∧
  ∀ qs, Large (b.before+1) xs qs →
    Invoked b (.ofNat 0) (active qs) (trace (b.before+1) qs).history b.final

theorem direct (q : Query) : Body.direct.eval (.ofNat 0) (issue q) = some (.raise (.ofNat 0)) := rfl

private theorem step0 :
    (fun q => Body.first.eval (.ofNat 0) (issue q)) =
      (fun _ => some (Reply.raise (.ofNat 1))) := by kernel_rfl
private theorem step3 :
    (fun q => Body.third.eval (.ofNat 2) (issue q)) =
      (fun _ => some (Reply.raise (.ofNat 3))) := by kernel_rfl
private theorem step1 :
    (fun q => Body.third.eval (.ofNat 0) (issue q)) =
      (fun q => (difference q.1 q.2).bind fun r => some (Reply.next (.ofNat 1) r)) := by kernel_rfl
private theorem step2 :
    (fun q => Body.third.eval (.ofNat 1) (issue q)) =
      (fun q => (difference q.1 q.2).bind fun r => some (Reply.next (.ofNat 2) r)) := by kernel_rfl

theorem first (q : Query) : Body.first.eval (.ofNat 0) (issue q) =
    some (.raise (.ofNat 1)) := congrFun step0 q
theorem third (q : Query) : Body.third.eval (.ofNat 2) (issue q) =
    some (.raise (.ofNat 3)) := congrFun step3 q

theorem one {q : Query} {v} (sub : difference q.1 q.2 = some v) :
    Body.third.eval (.ofNat 0) (issue q) = some (.next (.ofNat 1) v) := by
  have yes := congrFun step1 q
  rw [sub] at yes
  exact yes

theorem two {q : Query} {v} (sub : difference q.1 q.2 = some v) :
    Body.third.eval (.ofNat 1) (issue q) = some (.next (.ofNat 2) v) := by
  have yes := congrFun step2 q
  rw [sub] at yes
  exact yes

end JsProof.Test262.ArraySortAbort
