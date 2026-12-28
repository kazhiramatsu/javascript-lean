import Test262IteratorAttemptTrigger

/-!
Read the expected arrays from the branch that actually ran.
Columns derive from real Invocation.args in event order. The result
array comparison uses Get, so the missing own slot of a sparse map
can compare equal to an explicitly expected undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open ArrayCallback (Event)

def resolve (env : Assignments) : Leaf → Option V
  | .scalar d => some (.primitive d)
  | .receiver => some (.object owner)
  | .marker => env.marker.map Objects.Value.primitive

def values (env : Assignments) : Vector → Option (List V)
  | .immediate items => items.mapM (resolve env)
  | .variableRef name => do
    let (_,items) ← env.variables.find? (fun pair => pair.1 == name)
    items.mapM (resolve env)

def column (k : Nat) : List Event → Option (List V)
  | [] => some []
  | ev::rest => do
    let some fn := ev.call | column k rest
    let x ← (fn.args.drop k).head?
    return x::(← column k rest)

def columns (env : Assignments) (events : List Event) : Nat → List Vector → Bool
  | _,[] => true
  | k,vec::more =>
    (values env vec).any (fun xs => decide (column k events = some xs)) &&
    columns env events (k+1) more

inductive Recorded (env : Assignments) (events : List Event) : Nat → List Vector → Prop
  | done : Recorded env events k []
  | more : values env vec = some xs → column k events = some xs →
      Recorded env events (k+1) rest → Recorded env events k (vec::rest)

theorem columns_iff {env events k vs} :
    columns env events k vs = true ↔ Recorded env events k vs := by
  induction vs generalizing k with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons vec rest ih =>
    rw [columns,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩
      cases result : values env vec with
      | none => rw [result] at head;cases head
      | some xs =>
        rw [result] at head
        exact .more result (of_decide_eq_true head) tail
    · intro run
      cases run with
      | more result head tail =>
        rw [result]
        exact ⟨decide_eq_true head,tail⟩

def slots (h : Memory) (id : ObjectId) : Nat → List V → Bool
  | _,[] => true
  | k,x::xs => decide (Indexed.read h id (indexKey k) = some x) && slots h id (k+1) xs

inductive Reads (h : Memory) (id : ObjectId) : Nat → List V → Prop
  | done : Reads h id k []
  | next : Indexed.read h id (indexKey k) = some x → Reads h id (k+1) xs → Reads h id k (x::xs)

theorem slots_iff {h id k xs} : slots h id k xs = true ↔ Reads h id k xs := by
  induction xs generalizing k with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons x xs ih =>
    rw [slots,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨head,tail⟩;exact .next head tail
    · intro ok;cases ok with | next head tail => exact ⟨head,tail⟩

def scalarResult (env : Assignments) : Check → Option V
  | .literal x => some (.primitive x)
  | .last name => do
    let xs ← values env (.variableRef name)
    xs.reverse.head?
  | .list _ => none

def matchesResult (env : Assignments) (h : Memory) (id : ObjectId) (result : V) :
    Check → Bool
  | .list vec => (values env vec).any fun xs =>
    decide (result = .object id ∧ Indexed.read h id lengthKey = some (ArrayFrom.index xs.length)) &&
    slots h id 0 xs
  | x => decide (scalarResult env x = some result)

def Satisfied (env : Assignments) (h : Memory) (id : ObjectId) (result : V) :
    Check → Prop
  | .list vec => ∃ xs, values env vec = some xs ∧ result = .object id ∧
      Indexed.read h id lengthKey = some (ArrayFrom.index xs.length) ∧ Reads h id 0 xs
  | x => scalarResult env x = some result

theorem matches_iff {env h id result check} :
    matchesResult env h id result check = true ↔ Satisfied env h id result check := by
  cases check with
  | last | literal => rw [matchesResult,Satisfied,decide_eq_true_eq] <;> intro _ eq <;> cases eq
  | list vec =>
    rw [matchesResult,Satisfied]
    constructor
    · intro ok
      cases hit : values env vec with
      | none => rw [hit] at ok;cases ok
      | some xs =>
        rw [hit] at ok
        obtain ⟨shape,reads⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨array,length⟩ := of_decide_eq_true shape
        exact ⟨xs,rfl,array,length,slots_iff.mp reads⟩
    · rintro ⟨xs,hit,array,length,reads⟩
      rw [hit]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨array,length⟩,slots_iff.mpr reads⟩
end JsProof.Test262.IteratorAttempt
