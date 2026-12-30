import Test262StringThisFailureTable

/-! A projection retaining the String prototype, Number and Function
prototype chains, the shared call intrinsic, and each distinct method.
Other fields cannot be reached along the two lookup paths. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringThisFailure
open Objects
open Values (Text Number)
open StringScripts (World State proto getter)
open PrimitiveHome (key)

def callable := proto 1
def heap : World :=
  ⟨[{},proto 0 [(key "call",BoxedBrand.link 3)],proto 0,callable,
     prototype,callable] ++ List.replicate 49 callable,{}⟩

theorem read {a : Slot} (hit : prototype.own k = some a.desc) :
    Get getter heap 4 k (.object 4) 2 (.normal a.value,heap) := by
  refine ⟨some ⟨4,a.desc⟩,.own (o := prototype) rfl hit,?_⟩
  cases a <;> exact .data

def findsCall (i : Nat) :=
  Get getter heap i (key "call") (.object i) 2 (.normal (.object 3),heap)

theorem inherited (node : heap.node i = some callable) : findsCall i := by
  refine ⟨some ⟨1,BoxedBrand.link 3⟩,.parent (j := 1) node rfl rfl ?_,.data⟩
  exact .own (o := proto 0 [(key "call",BoxedBrand.link 3)]) rfl rfl

theorem missing :
    Get getter heap 2 (key "call") Slot.width.value 2 (.normal .undef,heap) :=
  ⟨none,.parent (j := 0) (o := proto 0) rfl rfl rfl (.missing (o := {}) rfl rfl rfl),
    .absent⟩

theorem string_constructor : findsCall 5 := inherited rfl

theorem node (ok : i ≤ 48) : heap.node (6+i) = some callable := by
  suffices ∀ (n i : Nat), i < n → (⟨List.replicate n callable,{}⟩ : World).node i = some callable by
    rw [Nat.add_comm]
    exact this 49 i (Nat.lt_succ_of_le ok)
  intro n
  induction n with
  | zero => intro i bad; cases bad
  | succ n ih =>
    intro i good
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ good)

theorem method (ok : i ≤ 48) : findsCall (6+i) := inherited (node ok)

theorem iterator_method :
    Get getter heap 4 iterator (.object 4) 2 (.normal (.object 54),heap) ∧
    findsCall 54 := ⟨read (a := .member 48) rfl,method (i := 48) (Nat.le_refl _)⟩

end JsProof.Test262.StringThisFailure
