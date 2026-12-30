import Test262SmGeneratorRuntimeRealm
import ObjectArraySortStable

/-!
All comparisons use the ordinary own-key sequence. String keys are stably sorted as UTF-16 strings and the complete descriptor flags of each of three fields are compared, independently of field values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta

def entries : List Text → Nat → List ArraySort.Entry
  | [],_ => []
  | s::ss,n => ⟨.text s,n,.primitive (.text s)⟩ :: entries ss (n+1)

theorem start_at {ss : List Text} {n : Nat} {x} (mem : x ∈ entries ss n) : n ≤ x.index := by
  induction ss generalizing n with
  | nil => cases mem
  | cons s ss ih =>
    cases mem with
    | head => exact Nat.le_refl _
    | tail _ part => exact Nat.le_trans (Nat.le_succ _) (ih part)

theorem earlier (ss : List Text) (n : Nat) : (entries ss n).Pairwise ArraySort.Earlier := by
  induction ss generalizing n with
  | nil => exact .nil
  | cons s ss ih => exact .cons (fun _ seen => start_at seen) (ih _)

def names (o : Object) : List Text := o.ownKeys.filterMap fun
  | .string name => some name
  | _ => none

def symbols (o : Object) : List Key := o.ownKeys.filter fun
  | .symbol _ => true
  | _ => false

def sorted (ss : List Text) := (ArraySort.order (entries ss 0)).map ArraySort.Entry.value

def Sorted (ss : List Text) (vs : List V) :=
  ∃ out, ArraySort.Stable (entries ss 0) out ∧ out.map ArraySort.Entry.value = vs

theorem sorted_iff : sorted ss = vs ↔ Sorted ss vs := by
  refine ⟨fun ok => ⟨_,ArraySort.ordered (earlier ss 0),ok⟩,?_⟩
  rintro ⟨out,stable,shown⟩
  rw [sorted,(ArraySort.stable_iff (earlier ss 0)).mpr stable,shown]

def f := fn functionProto "f" 0 [link 16 true]
def g := generatorObject 18 "g" one
def common : Object :=
  {prototype := some iteratorProto, properties := [
    hidden "constructor" (.object generatorBase),
    methodSlot .next,methodSlot .leave,methodSlot .raise,tagged "Generator"]}

def fields := [str "length",str "name",str "prototype"]

def Compared (a b : Object) (k : V) :=
  ∃ name x y writable enumerable configurable,
    k = .primitive (.text name) ∧
    a.own (.string name) = some (.data x writable enumerable configurable) ∧
    b.own (.string name) = some (.data y writable enumerable configurable)

structure ComparedNames : Prop where
  first : declared.heap.node 17 = some f
  second : declared.heap.node 19 = some g
  ordinary : Sorted (names f) fields
  generator : Sorted (names g) fields
  length : fields.length = 3
  descriptors : ∀ v ∈ fields, Compared f g v
  iterator : iter.heap.node generatorProto = some common
  tags : symbols common = [tag]
  instancePrototype : declared.heap.node 18 = some prototypeObject
  empty : names prototypeObject = []

theorem compared : ComparedNames := by
  refine ⟨rfl,rfl,sorted_iff.mp rfl,sorted_iff.mp rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  intro v mem
  rcases List.mem_cons.mp mem with a|tail
  · exact ⟨_,_,_,_,_,_,a,rfl,rfl⟩
  rcases List.mem_cons.mp tail with a|tail
  · exact ⟨_,_,_,_,_,_,a,rfl,rfl⟩
  exact ⟨_,_,_,_,_,_,List.mem_singleton.mp tail,rfl,rfl⟩

def expected (ss : List Text) := decide (sorted (names common) = sorted ss)

theorem expected_iff : expected ss = true ↔ ∃ values, Sorted (names common) values ∧ Sorted ss values := by
  rw [expected,decide_eq_true_iff]
  refine ⟨fun same => ⟨_,sorted_iff.mp same,sorted_iff.mp rfl⟩,?_⟩
  rintro ⟨_,a,b⟩
  exact (sorted_iff.mpr a).trans (sorted_iff.mpr b).symm

end JsProof.Test262.SmGeneratorRuntime
