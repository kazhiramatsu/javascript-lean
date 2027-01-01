import FlowClassTrapFrameRead

/-! Declare a slot or assign an existing mutable cell. Array allocation
    registers fresh identities before subsequent trap operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found)

def declare (x : String) (v : V) : Code Unit :=
  .read fun s => fetch (bind s.vars x v) fun env => .write {s with vars := env} (.done ())

theorem declare_effect (x v s) :
    effect (declare x v) s = (s.declare x v).map receipt := by
  rw [declare,effect,StoreState.declare]
  apply found
  intro env
  rfl

def assign (x : String) (v : V) : Code Unit :=
  .read fun s => insist (s.cells.contains x) <|
    fetch (change s.vars x v) fun env => .write {s with vars := env} (.done ())

theorem assign_effect (x v s) :
    effect (assign x v) s = (s.assign x v).map receipt := by
  rw [assign,effect,StoreState.assign]
  apply allow
  intro _
  apply found
  intro env
  rfl

def reserve : List String → Code Unit
  | [] => .done ()
  | x::xs => (declare x .undef).bind fun _ =>
    .read fun s => .write {s with cells := x :: s.cells} (reserve xs)

theorem reserve_effect (xs s) : effect (reserve xs) s = (s.reserve xs).map receipt := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [reserve,StoreState.reserve]
    apply Flow.Linear.Framed.then_heap (declare_effect x .undef s)
    intro t
    exact ih _

def fresh (o : Object) : Code ObjectId := emit fun s => s.fresh o

theorem fresh_effect (o s) : effect (fresh o) s = some (s.fresh o) := rfl

def array (n : Nat) (xs : List V) : Code ObjectId :=
  (fresh (arrayObject n xs)).bind fun i =>
  .read fun s => .write {s with arrays := i :: s.arrays} (.done i)

theorem array_effect (n xs s) : effect (array n xs) s = some (s.array n xs) := by
  rw [array,sequence,fresh_effect]
  rfl

end JsProof.Test262.ProxyCall.TrapFlow
