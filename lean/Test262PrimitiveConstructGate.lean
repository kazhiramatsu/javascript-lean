import Test262PrimitiveHome
import Test262ConstructorCalls
import ObjectArrayCreate

/-! IsConstructor and direct construction are different observations.
The harness constructs an empty ordinary function with a built-in as
its newTarget. Only the gate is shared with the standard-method model. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveConstruct
open Objects PrimitiveHome

inductive Target where
  | emptyFunction
  | intrinsic (family : Family)
  | standardMethod (entry : Properties.Method)

inductive HasConstruct : Target → Prop where
  | empty : HasConstruct .emptyFunction
  | big : HasConstruct (.intrinsic .bigInt)
  | symbol : HasConstruct (.intrinsic .symbol)

-- The older harness gate observes only whether a callable also
-- has [[Construct]]. No invocation uses this projection.
def capability : Target → Constructors.Callable
  | .emptyFunction | .intrinsic _ => .ordinary
  | .standardMethod method => .method method

theorem capability_iff (t : Target) :
    Constructors.isConstructor (capability t) = true ↔ HasConstruct t := by
  cases t with
  | emptyFunction => exact ⟨fun _ => .empty,fun _ => rfl⟩
  | intrinsic f =>
    cases f with
    | bigInt => exact ⟨fun _ => .big,fun _ => rfl⟩
    | symbol => exact ⟨fun _ => .symbol,fun _ => rfl⟩
  | standardMethod => exact ⟨fun no => (by cases no),fun no => by cases no⟩

theorem gates (t n : Target) :
    Constructors.reflectConstructGate (capability t) (capability n) = .proceed ↔
    HasConstruct t ∧ HasConstruct n := by
  rw [← capability_iff,← capability_iff,Constructors.reflectConstructGate]
  cases Constructors.isConstructor (capability t) <;>
    cases Constructors.isConstructor (capability n)
  · exact ⟨fun no => (by cases no),fun no => by cases no.1⟩
  · exact ⟨fun no => (by cases no),fun no => by cases no.1⟩
  · exact ⟨fun no => (by cases no),fun no => by cases no.2⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

def emptyList := Arrays.build none 0 []
def listHeap : Heap Unit := ⟨[emptyList],()⟩

def EmptyArguments : Prop :=
  Arrays.literal none [] = some emptyList ∧ Arrays.lengthOf emptyList = some (0,true) ∧
  ∀ call : Calls Unit, Get call listHeap 0 Assign.lengthKey (.object 0) 1
    (.normal (.primitive (.number (.ofNat 0))),listHeap)

theorem empty_arguments : EmptyArguments :=
  ⟨rfl,Arrays.build_length (n:=0) none [] (by decide),
    fun _ => ⟨_,.own (o := emptyList) (d := Arrays.lengthDesc 0 true) rfl rfl,.data⟩⟩

def instanceProto (f : Family) : Object :=
  {prototype := some (address .current f.proto)}

-- The ordinary constructor body contains no statements. A fresh
-- ordinary object inherits newTarget.prototype but receives no
-- internal primitive payload. The body has no explicit return.
structure Reflects (f : Family) : Prop where
  target : HasConstruct .emptyFunction
  newTarget : HasConstruct (.intrinsic f)
  list : EmptyArguments
  linked : Linked .current f
  allocated : ∃ h, initial.allocate (instanceProto f) = (fresh,h) ∧
    initial.node fresh = none ∧ h.node fresh = some (instanceProto f) ∧
    (∀ r k, h.node (address r k) = some (contents r k))
  ordinary : ∀ z, ¬ BigIntMethod.Branded .ordinary z

theorem reflects (f : Family) : Reflects f :=
  ⟨.empty,(capability_iff _).mp rfl,empty_arguments,linked _ _,
    ⟨(initial.allocate (instanceProto f)).2,rfl,initial.allocate_fresh (instanceProto f),initial.node_allocate (instanceProto f),
      fun r k => Heap.allocate_preserves (stored r k) (instanceProto f)⟩,
    fun z => (BigIntMethod.ordinary_never_branded z).1⟩

def helper (f : Family) : Bool :=
  match Constructors.reflectConstructGate .ordinary (capability (.intrinsic f)) with
  | .proceed => true
  | _ => false

theorem helper_iff : helper f = b ↔ Reflects f ∧ b = true := by
  have success := (gates .emptyFunction (.intrinsic f)).mpr
    ⟨(reflects f).target,(reflects f).newTarget⟩
  rw [helper,← show capability .emptyFunction = .ordinary from rfl,success]
  exact ⟨fun ok => ⟨reflects f,ok.symm⟩,fun h => h.2.symm⟩

end JsProof.Test262.PrimitiveConstruct
