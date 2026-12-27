import Test262Reflexivity
import ObjectArrayEnds
import ObjectArrayAssign
import ObjectArrayCreate

/-!
Use the array end operation, length capture, indexed writes, resize and mutation trace on a fresh array. The prototype projection is empty for the observed length and index keys. The native push operation is selected by the checked syntax. Only normal writes are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Order
open Values
open Objects.Assign (bind_some_iff)

abbrev Store := Objects.Heap Unit

def payload (x : Text) := Objects.Value.primitive (.text x)

def initial : Store := ⟨[Objects.Arrays.build none 0 []],()⟩
def one (x : Text) : Store := ⟨[Objects.Arrays.build none 1 [some (payload x)]],()⟩
def two (x y : Text) : Store :=
  ⟨[Objects.Arrays.build none 2 [some (payload x),some (payload y)]],()⟩

def unavailable : Objects.Calls Unit := fun _ _ _ t => (.typeError,t)

def measure (h : Store) : Objects.Value → Option (Objects.Outcome Unit Objects.ArraySearch.Offset)
  | .primitive (.number n) => some (.normal (Objects.ArraySearch.truncate n),h)
  | _ => none

def store (h : Store) (id : Nat) (key : Objects.Key) (v : Objects.Value) :
    Option (Objects.Outcome Unit Unit) := do
  let (.normal true,t) ← Objects.Arrays.write (fun t => (.object 1,t)) h id key v | none
  return (.normal (),t)

def ops : Objects.ArrayEdit.Ops Unit where
  base := Objects.ArraySearch.ordinary unavailable (fun _ _ => none) measure
  allocate _ _ _ := none
  create _ _ _ _ := none
  put := store
  erase _ _ _ := none

def prepare (h : Store) (x : Text) :=
  Objects.ArrayEnds.prepare ops h .push (.object 0) [payload x]

def push (h : Store) (x : Text) : Option (Number × Store) := do
  let (.normal plan,t) ← prepare h x | none
  let trace ← Objects.ArrayEdit.perform ops t plan.script
  let .normal () := trace.result | none
  let .primitive (.number n) := plan.answer | none
  return (n,trace.heap)

structure Pushed (h : Store) (x : Text) (n : Number) (u : Store) : Prop where
  execution : ∃ plan t trace, prepare h x = some (.normal plan,t) ∧
    Objects.ArrayEdit.Steps ops t plan.script trace ∧ trace.result = .normal () ∧
      plan.answer = .primitive (.number n) ∧ trace.heap = u

theorem pushed {h x n u} (ok : push h x = some (n,u)) : Pushed h x n u := by
  unfold push at ok
  obtain ⟨⟨r,t⟩,first,ok⟩ := bind_some_iff.mp ok
  cases r with
  | throwValue | typeError => cases ok
  | normal p =>
    obtain ⟨tr,trace,ok⟩ := bind_some_iff.mp ok
    split at ok
    next result =>
      split at ok
      next value answer =>
        cases ok
        exact ⟨p,t,tr,first,Objects.ArrayEdit.perform_iff.mp trace,result,answer,rfl⟩
      next => cases ok
    next => cases ok

theorem push_first (x : Text) : push initial x = some (.ofNat 1,one x) := by
  have eq : (fun x => push initial x) =
      (fun x => some (Number.ofNat 1,one x)) := by kernel_rfl
  exact congrFun eq x

theorem push_next (x y : Text) : push (one x) y = some (.ofNat 2,two x y) := by
  have eq : (fun x y => push (one x) y) =
      (fun x y => some (Number.ofNat 2,two x y)) := by kernel_rfl
  exact congrFun (congrFun eq x) y

end JsProof.Test262.DynamicOption.Order
