import FlowArrayFromCellsCopy
import FlowIndexedRead
import FlowLinearQueryChecks

/-! Read one property at a time and distinguish a missing value from a
missing operation. The loop obtains its bound from the selected object,
so comparing an array with a shorter control cannot extend the range. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}
open Flow.Linear.Query (eval then_iff require_iff)

def read (h : Memory) (i : Nat) (k : Key) : Code Unit V :=
  (isolate h (Flow.IndexedRead.read i k)).bind fun item => .done item.1

theorem read_eq (h : Memory) (i : Nat) (k : Key) :
    eval (read h i k) = Indexed.read h i k := by
  rw [read,Flow.Linear.Query.bind,Flow.Linear.Query.run,Flow.IndexedRead.read_effect]
  cases Indexed.read h i k <;> rfl

def size (h : Memory) (i : Nat) : Code Unit Nat :=
  (read h i lengthKey).bind fun
    | .primitive (.number x) => .done (Objects.ArraySearch.toLength (Objects.ArraySearch.truncate x))
    | _ => .blocked "unsupported length"

theorem size_eq (h : Memory) (i : Nat) : eval (size h i) = Indexed.size h i := by
  rw [size,Flow.Linear.Query.bind,read_eq,Indexed.size]
  apply Flow.Linear.continue_eq
  intro z
  cases z with
  | primitive a => cases a <;> rfl
  | _ => rfl

def equal (h : Memory) (i : Nat) (k : Key) (v : V) :=
  (read h i k).bind fun got => insist (decide (got = v)) (.done ())

theorem equal_iff {k : Key} {x : V} :
    eval (equal h i k x) = some () ↔ Indexed.read h i k = some x := by
  rw [equal,Flow.Linear.Query.bind,read_eq]
  cases Indexed.read h i k with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some y =>
    dsimp only [Bind.bind,Option.bind]
    rw [require_iff,decide_eq_true_eq,Option.some.injEq]
    exact and_iff_left rfl

def each (step : Nat → Code Unit Unit) : Nat → Code Unit Unit
  | 0 => .done ()
  | n+1 => (each step n).bind fun _ => step n

theorem each_iff {step : Nat → Code Unit Unit} {test : Nat → Bool}
    (law : ∀ k, eval (step k) = some () ↔ test k = true) :
    eval (each step n) = some () ↔ everyIndex test n = true := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih => rw [each,then_iff,ih,law,everyIndex,Bool.and_eq_true]

def pair (h : Memory) (i j k : Nat) :=
  (read h i (indexKey k)).bind fun x => equal h j (indexKey k) x

theorem pair_iff (k : Nat) : eval (pair h i j k) = some () ↔ equalRead h i j k = true := by
  rw [pair,Flow.Linear.Query.bind,read_eq,equalRead]
  cases Indexed.read h i (indexKey k) with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some x =>
    dsimp only [Bind.bind,Option.bind]
    rw [equal_iff,decide_eq_true_eq]

def compare (h : Memory) (i j bound : Nat) :=
  (size h bound).bind fun len => insist (decide (len ≤ 16)) (each (pair h i j) len)

theorem compare_iff {bound} :
    eval (compare h i j bound) = some () ↔ loop h i j bound = true := by
  rw [compare,Flow.Linear.Query.bind,size_eq,loop]
  cases Indexed.size h bound with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some len =>
    dsimp only [Bind.bind,Option.bind]
    rw [require_iff,each_iff pair_iff,Bool.and_eq_true]

end JsProof.Test262.IteratorCellsComposition
