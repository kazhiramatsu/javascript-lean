import Test262TypedArrayResizeSize
import Test262Methods

/-! Slot, method identity and property resolution before each call.
All admitted methods first validate the receiver. sort first accepts
the omitted comparator. The two typeof expectations are independent. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 5000

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayStates

def resizeEntry : Properties.Method := ⟨["ArrayBuffer","prototype"],"resize","resize",1⟩

theorem resize_intrinsic :
    Constructors.Binds (Properties.standard "ArrayBuffer") ["ArrayBuffer","prototype","resize"]
      resizeEntry ∧ Constructors.isConstructor (.method resizeEntry) = false :=
  ⟨Constructors.lookup_iff.mp rfl,rfl⟩

private theorem present (op : Op) : (resolve .prototype op.name).isSome = true := by
  cases op <;> rfl

def Op.entry (op : Op) := (resolve .prototype op.name).get (present op)

theorem Op.located (op : Op) : resolve .prototype op.name = some op.entry := by
  cases op <;> rfl

theorem Op.route (op : Op) :
    op.entry.route = .validate ∨ (op = .sort ∧ op.entry.route = .comparator) := by
  cases op <;> first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩

theorem Op.callable (op : Op) (h : Store) :
    typeName h (.object op.entry.id) = "function" ∧
    shared .prototype (.named op.name) =
      some (.data (.object op.entry.id) true false true) := by
  refine ⟨?_,(method_link op.located).2⟩
  rw [typeName,(method_flags h op.located).1];rfl

theorem widths (kind : Element) :
    own kind .constructor (.named "BYTES_PER_ELEMENT") =
      some (.data (number kind.bytes) false false false) ∧ kind.bytes ≤ 8 :=
  ⟨rfl,by cases kind <;> decide⟩

def Args.values : Args → List V
  | .empty => []
  | .zero => [number 0]
  | .bigZero => [.primitive (.big 0)]
  | .twoZeros => [number 0,number 0]
  | .comma => [string ","]
  | .callback _ => [.object callbackId]

theorem Call.before {call : Call} (allowed : call.supported = true) (h : Store) :
    enter h target call.args.values call.op.entry.route =
      enter h target call.args.values .validate := by
  rcases call.op.route with ordinary | ⟨sorting,cmp⟩
  · rw [ordinary]
  · rw [cmp]
    apply comparison_valid
    obtain ⟨op,a⟩ := call
    change op = .sort at sorting
    subst op
    cases a <;> first | rfl | cases allowed

def Enters (l : Layout) (n : Nat) (c : Call) (result : Option Observation) : Prop :=
  let h := projection l.kind .prototype (.named c.op.name)
  let k := TypedArrayProperties.propertyKey (.named c.op.name)
  (∀ callbacks : Calls Unit, Get callbacks h (address .prototype l.kind) k target 2
    (.normal (.object c.op.entry.id),h)) ∧
  TypedArrayBrands.call (l.store (.live n)) (.object c.op.entry.id) target c.args.values = result

theorem invoked {c : Call} (ok : c.supported = true) (s : Setup) (k : Element) (n : Nat) :
    Enters (s.layout k) n c (if s.endByte k ≤ n then none else some (.fail .bounds)) := by
  have link := inherited_method c.op.located (s.layout k) (.live n) c.args.values
  refine ⟨link.1,?_⟩
  rw [link.2,Call.before ok]
  split
  · rename_i fits
    exact valid_receiver (live ((geometry ..).mpr fits))
  · rename_i bad
    exact validate_first ((out_iff ..).mpr (Nat.lt_of_not_ge bad))

theorem outside {c : Call} (ok : c.supported = true) {s : Setup} {k : Element} {n : Nat}
    (short : n < s.endByte k) :
    Enters (s.layout k) n c (some (.fail .bounds)) := by
  have step := invoked ok s k n
  rw [ite_eq_right (Nat.not_le_of_gt short)] at step
  exact step

theorem inside {c : Call} (ok : c.supported = true) {s : Setup} {k : Element} {n : Nat}
    (fits : s.endByte k ≤ n) : Enters (s.layout k) n c none := by
  have step := invoked ok s k n
  rw [ite_eq_left fits] at step
  exact step

end JsProof.Test262.TypedArrayResize
