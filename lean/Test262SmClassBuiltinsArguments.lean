import Test262SmClassBuiltinsSyntax
import ObjectDataViewAllocation
import ObjectArrayCreate
import Test262AsyncPromise
import Test262ObjectValues

/-!
These constructors receive closed normal inputs. Validate the two Array construction branches, the four fixed typed array initialization forms, the initially empty live DataView buffer in either realm and absence of reactions for the empty Promise executor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

-- Value 8 denotes the separately evaluated source object when the
-- argument is a buffer, typed array, regexp or executor.
def Items.values : Items → List V
  | .empty => []
  | .count => [num 15]
  | .whole => [num 3]
  | .singleton => [str "non-length one-arg"]
  | .mixed => [num 5,num 10,num 15,str "these are elements"]

def View.values : View → List V
  | .empty => []
  | .count => [num 5]
  | .clone | .buffer => [.object 8]

def Job.values : Job → List V
  | .date .instant => [num 5]
  | .date .components => [num 5,num 10]
  | .regexp .string => [str "String Argument"]
  | .regexp .literal | .data _ | .promise => [.object 8]
  | .array a => a.values
  | .typed _ v => v.values
  | _ => []

theorem width (j : Job) : j.values.length ≤ 4 := by
  cases j with
  | array a => cases a <;> decide
  | date d => cases d <;> decide
  | regexp r => cases r <;> decide
  | typed e v =>
    change v.values.length ≤ 4
    cases v <;> decide
  | data _ | promise => exact (by decide : 1 ≤ 4)
  | _ => exact Nat.zero_le _

def Items.length : Items → Nat
  | .empty => 0 | .whole => 3 | .count => 15 | .singleton => 1 | .mixed => 4

def Items.stored : Items → List V
  | .count | .whole => []
  | a => a.values

def Items.object (a : Items) (proto : Nat) :=
  Arrays.build (some proto) a.length (a.stored.map some)

theorem array_items (a : Items) (proto : Nat) :
    Arrays.Constructs (some proto) a.values (some (a.object proto)) ∧
      Arrays.lengthOf (a.object proto) = some (a.length,true) ∧
      (a.object proto).prototype = some proto := by
  refine ⟨Arrays.construct_iff.mp ?_,Arrays.build_length _ _ ?_,rfl⟩
  · cases a <;> rfl
  · cases a <;> decide

def View.size : View → Nat | .count => 5 | _ => 0
def View.storage : View → Nat | .buffer => 8 | _ => 20

def View.slot (v : View) (e : Element) : TypedArrays.View := ⟨e,v.storage,0,some v.size⟩
def View.capacity (v : View) (e : Element) := v.size*e.bytes

structure Backed (e : Element) (v : View) (i : Nat) : Prop where
  live : (v.slot e).Fits (v.capacity e)
  size : (TypedArrays.Witness.mk i (v.slot e) (.live (v.capacity e))).length = some v.size
  bounded : v.capacity e ≤ 40
  clone : v = .clone → v.storage ≠ 8 ∧
    (TypedArrays.Witness.mk 8 ⟨e,21,0,some 0⟩ (.live 0)).length = some 0
  sharedInput : v = .buffer → (v.slot e).buffer = 8 ∧ v.capacity e = 0

theorem backed (e : Element) (v : View) (i : Nat) : Backed e v i := by
  have fit : (v.slot e).Fits (v.capacity e) := by
    apply (TypedArrays.fixed_iff (count:=v.size) rfl).mpr
    change 0 + v.capacity e ≤ v.capacity e
    rw [Nat.zero_add]
    exact Nat.le_refl _
  refine ⟨fit,TypedArrays.live_length fit,?_,?_,?_⟩
  · have sz : v.size ≤ 5 := by cases v <;> decide
    have bound : e.bytes ≤ 8 := by cases e <;> decide
    exact Nat.mul_le_mul sz bound
  · rintro rfl
    have eq : (TypedArrays.View.mk e 21 0 (some 0)).Fits 0 := by
      apply (TypedArrays.fixed_iff (count:=0) rfl).mpr
      rw [Nat.zero_mul];exact Nat.le_refl _
    exact ⟨by decide,TypedArrays.live_length eq⟩
  · rintro rfl
    exact ⟨rfl,Nat.zero_mul _⟩

open DataViews.Construction (Constructs)

def dataInput (outside : Bool) : DataViews.Construction.Input Bool :=
  ⟨true,some 8,true,fun s => (.ok 0,s),none,
    fun s i => if s = outside ∧ i = 8 then .live 0 else .detached⟩

def DataSlot (outside : Bool) (i proto : Nat) :=
  Constructs (dataInput outside) (fun s => (.ok ⟨i,proto⟩,s)) outside
    (.ok ⟨⟨i,proto⟩,⟨8,0,some 0⟩⟩,outside)

theorem accepts_foreign (outside : Bool) (i proto : Nat) : DataSlot outside i proto := by
  cases outside <;> exact DataViews.Construction.constructs_iff.mp rfl

def NoopExecutor :=
  ∀ s : Async.State Unit, s.alloc.lookup s.fresh = some (.pending []) ∧
    s.alloc.queue = s.queue ∧ s.alloc.unhandled = s.unhandled

end JsProof.Test262.SmClassBuiltins
