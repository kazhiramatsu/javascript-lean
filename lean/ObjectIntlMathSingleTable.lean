import ObjectIntlBindPair
import ObjectArrayDenseTrace

/-!
Project the callback's heap to the source table. Every callback receives a distinct pair. ArrayBindingPattern reads both elements by iterator steps and then closes the cursor, preserving the rest of the table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.MathSingle
open Values (Datum)
open ArrayJoin (item)
open ArrayCallback (Executes)
open ArrayCallback.Dense (buffer ops request events)

abbrev Row := Datum × Datum
def pair (r : Row) := ArrayJoin.Dense.array id [.primitive r.1,.primitive r.2]
def ids : Nat → List Row → List Value
  | _,[] => []
  | k,_::xs => .object k::ids (k+1) xs

def table (xs : List Row) : Heap Unit := ⟨[{},BindPair.parent,BindPair.proto,
    buffer none (ids 4 xs)] ++ xs.map pair,()⟩

theorem size (xs : List Row) (k) : (ids k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih _)

theorem position {i : Nat} {r : Row} {xs : List Row} (seen : item xs i = some r)
    (k) : item (ids k xs) i = some (.object (k+i)) := by
  induction xs generalizing k i with
  | nil => cases seen
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change item (ids (k+1) xs) i = _
      rw [ih seen,Nat.succ_add,Nat.add_succ]

theorem stored {i : Nat} {r : Row} {xs : List Row} (seen : item xs i = some r) :
    (Heap.mk (xs.map pair) ()).node i = some (pair r) := by
  induction xs generalizing i with
  | nil => cases seen
  | cons x xs ih =>
    cases i with
    | zero => cases seen;rfl
    | succ i => exact ih seen

theorem callback {i x xs} (seen : item xs i = some x) (fn k) :
    item (events 3 fn k xs) i = some (ArrayCallback.Dense.event 3 fn (k+i) x) := by
  induction xs generalizing k i with
  | nil => cases seen
  | cons y ys ih =>
    cases i with
    | zero => cases seen;rfl
    | succ i =>
      change item (events 3 fn (k+1) ys) i = _
      rw [ih seen,Nat.succ_add,Nat.add_succ]

def AtRow (xs : List Row) (i : Nat) (r : Row) :=
  item (ids 4 xs) i = some (.object (i+4)) ∧
  (∀ fn, item (events 3 fn 0 (ids 4 xs)) i =
    some (ArrayCallback.Dense.event 3 fn i (.object (i+4)))) ∧
    BindPair.Destructured (table xs) (i+4) (.primitive r.1) (.primitive r.2)

theorem bound {xs : List Row} {i r} (seen : item xs i = some r) :
    AtRow xs i r := by
  have hit := position seen 4
  rw [Nat.add_comm] at hit
  refine ⟨hit,?_,BindPair.bind ⟨rfl,rfl,rfl⟩ (stored seen)⟩
  intro fn
  rw [callback hit,Nat.zero_add]

def Visited (xs : List Row) :=
  ∀ call fn, Executes (ops call fn (fun _ => true)) (table xs) (request 3 fn)
    ⟨.normal .undef,table xs,events 3 fn 0 (ids 4 xs)⟩

theorem visited {xs : List Row} (small : xs.length ≤ Arrays.maxLength) :
    Visited xs := by
  have len : (ids 4 xs).length ≤ Arrays.maxLength := by rw [size];exact small
  intro call fn
  apply ArrayCallback.Dense.executes call fn (proto:=none) rfl len
  generalize ids 4 xs = vs
  induction vs with
  | nil => rfl
  | cons x vs ih => exact ih

end JsProof.Objects.Intl.MathSingle
