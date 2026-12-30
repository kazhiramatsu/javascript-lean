import Test262IntlDurationClockNumber
import ObjectIntlResultEntries

/-!
Initialize every record separately, place references in a dense Array, and complete a for-of traversal in source order. Preserve both the helper's direct reads and the intrinsic's ToDurationRecord reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationClock
open Values Objects


open Intl.Duration (Store Axis)
open Intl.Digits.Access (literal walk plain)
open IntlDurationPattern (direct data valid invoked Invoked)
abbrev Input := IntlDurationPattern.Fields

def decodeAll : List Fields → Option (List Input)
  | [] => some []
  | xs::tail => do return (← record xs)::(← decodeAll tail)

def batch (p : Program) : Option (List Input) := do
  let rows ← decodeAll p.values
  guard (0 < rows.length ∧ rows.length ≤ Arrays.maxLength)
  guard (rows.all valid)
  return rows

inductive Prepared : List Fields → List Input → Prop where
  | done : Prepared [] []
  | step : Literal xs row → Prepared tail rest → Prepared (xs::tail) (row::rest)

theorem decodedAll {xs rows} (ok : decodeAll xs = some rows) : Prepared xs rows := by
  induction xs generalizing rows with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [decodeAll] at ok
    obtain ⟨ys,v,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨vs,tail,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .step (recorded v) (ih tail)

def ids : Nat → List Input → List Objects.Value
  | _,[] => []
  | n,_::tail => .object n :: ids (n+1) tail

def table (rows : List Input) : Store :=
  ⟨{} :: ArrayJoin.Dense.array id (ids 2 rows) :: rows.map (fun xs => literal (data xs)),()⟩

structure Readback (h : Store) (i : ObjectId) (xs : Input) : Prop where
  node : h.node i = some (literal (data xs))
  call : Invoked false xs
  helper : ∀ call ks, Intl.Digits.Access.Walk call h i (literal (data xs)) ks
  input : ∀ call, Intl.Digits.Access.Walk call h i (literal (data xs))
    (Intl.Duration.order.map Axis.name)

inductive Traversal (h : Store) : List Input → List Objects.Value → Prop where
  | done : Traversal h [] []
  | visit : Readback h i xs → Traversal h rest vs →
      Traversal h (xs::rest) (.object i::vs)

variable {rows : List Input}

theorem visit {h : Store} (root : h.node 0 = some {}) (n : Nat)
    (portion : ∀ i, h.node (i+n) = Heap.node ⟨rows.map (fun xs => literal (data xs)),()⟩ i)
    (ok : rows.all valid = true) : Traversal h rows (ids n rows) := by
  induction rows generalizing n with
  | nil => exact .done
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have node : h.node n = some (literal (data row)) := by
      have seen := portion 0
      rw [Nat.zero_add] at seen
      exact seen
    refine .visit ⟨node,invoked ok.1 false,fun c ks => walk c root node (plain _) ks,
      fun c => walk c root node (plain _) _⟩ (ih (n+1) ?_ ok.2)
    intro i
    rw [Nat.add_comm n 1,← Nat.add_assoc]
    exact portion (i+1)

structure Ready (p : Program) (rows : List Input) : Prop where
  source : Prepared p.values rows
  live : 0 < rows.length
  array : Arrays.literal none ((ids 2 rows).map some) = (table rows).node 1
  values : Intl.ResultTable.Readable (table rows) 1 (ids 2 rows)
  consumed : Traversal (table rows) rows (ids 2 rows)

theorem count (n : Nat) : (ids n rows).length = rows.length := by
  induction rows generalizing n with
  | nil => rfl
  | cons _ _ ih => rw [ids,List.length_cons,List.length_cons,ih]

theorem ready {p} (h : batch p = some rows) : Ready p rows := by
  rw [batch] at h
  obtain ⟨ys,source,h⟩ := Assign.bind_some_iff.mp h
  by_cases bounds : 0 < ys.length ∧ ys.length ≤ Arrays.maxLength
  · rw [guard,ite_eq_left bounds] at h
    by_cases ok : ys.all valid = true
    · dsimp only [Bind.bind,Option.bind,Pure.pure] at h
      rw [guard,ite_eq_left ok] at h
      cases h
      have small : (ids 2 rows).length ≤ Arrays.maxLength := by rw [count];exact bounds.2
      refine ⟨decodedAll source,bounds.1,?_,Iteration.Indexed.Literal.dense _
        (show (table rows).node 1 = some (ArrayJoin.Dense.array id (ids 2 rows)) from rfl) small,
        visit rfl 2 (fun _ => rfl) ok⟩
      rw [Arrays.literal,List.length_map,ite_eq_left small]
      rfl
    · dsimp only [Bind.bind,Option.bind,Pure.pure] at h
      rw [guard,ite_eq_right ok] at h
      cases h
  · rw [guard,ite_eq_right bounds] at h
    cases h

end JsProof.Test262.IntlDurationClock
