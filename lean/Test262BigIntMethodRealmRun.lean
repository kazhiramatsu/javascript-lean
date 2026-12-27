import Test262PrimitiveHome

/-! A host call supplies a separate pristine global. A foreign Object
call on a BigInt boxes the converted payload using the foreign prototype.
The observed method is taken from the caller's own intrinsic table. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntMethodRealm
open Objects PrimitiveHome
open BigIntMethod (Origin Method)

def wrapper (origin : Origin) : Object := {prototype := some (address origin .proto)}

def payload (z : Int) (id : ObjectId) := if id = fresh then some z else none

structure Allocated (origin : Origin) (z : Int) (h : Heap Unit) : Prop where
  allocation : initial.allocate (wrapper origin) = (fresh,h)
  new : initial.node fresh = none
  own : h.node fresh = some (wrapper origin)
  data : payload z fresh = some z
  saved : ∀ r k, h.node (address r k) = some (contents r k)
  unbranded : ∀ r k, payload z (address r k) = none

theorem allocated (origin : Origin) (z : Int) :
    Allocated origin z (initial.allocate (wrapper origin)).2 := by
  refine ⟨rfl,initial.allocate_fresh (wrapper origin),initial.node_allocate (wrapper origin),rfl,
    fun r k => Heap.allocate_preserves (stored r k) (wrapper origin),?_⟩
  intro r k
  exact ite_eq_right (Nat.ne_of_lt (below r k))

structure Program where
  argument : Objects.Value
  method : Method
  radix : BigIntWidth.Input
  expected : Values.Datum
  deriving Repr, Lean.ToExpr

def Program.receiver (p : Program) :=
  BigIntMethod.Receiver.computed (some .foreign) p.argument

def check (p : Program) :=
  decide (BigIntMethod.invoke p.receiver p.method p.radix = some (.value p.expected))

structure Verified (p : Program) : Prop where
  caller : Bound .current
  external : Bound .foreign
  separate : ∀ a b, address .current a ≠ address .foreign b
  completed : ∃ z h, BigIntConversion.Called p.argument (.value z) ∧
    Allocated .foreign z h ∧
    BigIntMethod.Called (.boxed .foreign (.primitive (.big z))) p.method p.radix (.value p.expected)

theorem same_dispatch {x : Objects.Value} {z : Int}
    (computed : BigIntConversion.Called x (.value z)) (m : Method) (arg : BigIntWidth.Input) :
    BigIntMethod.invoke (.computed (some .foreign) x) m arg =
    BigIntMethod.invoke (.boxed .foreign (.primitive (.big z))) m arg := by
  have valid := BigIntMethod.brand_iff.mpr
    (BigIntMethod.Branded.computed (wrapper := some .foreign) computed)
  rw [BigIntMethod.invoke,valid,BigIntMethod.invoke];rfl

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨bound _,bound _,distinct,?_⟩
  rw [check,decide_eq_true_eq,Program.receiver] at ok
  cases converted : BigIntConversion.invoke p.argument with
  | none => rw [BigIntMethod.invoke,BigIntMethod.brand,converted] at ok;cases ok
  | some result =>
    cases result with
    | value z =>
      have success := BigIntConversion.called_iff.mp converted
      rw [same_dispatch success] at ok
      exact ⟨z,_,success,allocated _ _,BigIntMethod.invoke_iff.mp ok⟩
    | _ => rw [BigIntMethod.invoke,BigIntMethod.brand,converted] at ok;cases ok

theorem verified_iff : check p = true ↔ Verified p := by
  refine ⟨verified,fun done => ?_⟩
  obtain ⟨_,_,converted,_,called⟩ := done.completed
  rw [check,decide_eq_true_eq,Program.receiver,same_dispatch converted]
  exact BigIntMethod.invoke_iff.mpr called

end JsProof.Test262.BigIntMethodRealm
