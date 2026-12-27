import Test262TypedArrayTable

/-! An immutable intrinsic prefix, then the fresh objects allocated by
the closed Script. A DataView retains its buffer without acquiring any
TypedArray slots. The functions in the harness are never reassigned. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects TypedArrays

inductive Allocation where
  | plain | array | function | concise | descriptor (entry : Entry)
  | buffer (size : Capacity)
  | dataView (buffer : ObjectId) (offset size : Nat)
  | typed (view : View)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Node where
  | abstractCtor | prototype | concrete (kind : Element)
  | method (entry : Entry)
  | allocated (a : Allocation)
  deriving Repr, DecidableEq, Lean.ToExpr

def Node.constructible : Node → Bool
  | .abstractCtor | .concrete _ | .allocated .function => true
  | _ => false

def Node.callable : Node → Bool
  | .method _ | .allocated .concise => true
  | n => n.constructible

theorem callable_ctor {node : Node} (ctor : node.constructible = true) :
    node.callable = true := by
  cases node with
  | allocated a => cases a <;> first | rfl | cases ctor
  | _ => first | rfl | cases ctor

def abstractId : ObjectId := 0
def prototypeId : ObjectId := 1
def int8Id : ObjectId := 2

def Entry.id (e : Entry) := e.slot + 3
def cutoff := entries.length + 3

def intrinsic : ObjectId → Option Node
  | 0 => some .abstractCtor
  | 1 => some .prototype
  | 2 => some (.concrete .int8)
  | k+3 => (methodAt k).map Node.method

private def select : List Allocation → Nat → Option Allocation
  | [],_ => none
  | a :: _,0 => some a
  | _ :: xs,n+1 => select xs n

structure Store where
  objects : List Allocation := []
  symbols : Nat := 0
  locals : List (String × Objects.Value) := []
  deriving Repr, Lean.ToExpr

def Store.node (h : Store) (id : ObjectId) : Option Node :=
  if id < cutoff then intrinsic id
  else (select h.objects (id-cutoff)).map Node.allocated

def Store.next (h : Store) := cutoff + h.objects.length

def Store.push (h : Store) (a : Allocation) : Store :=
  {h with objects := h.objects ++ [a]}

def Store.allocate (h : Store) (a : Allocation) := (Objects.Value.object h.next,h.push a)

def Store.symbol (h : Store) := (Objects.Value.symbol h.symbols,{h with symbols := h.symbols+1})

def Store.slots (h : Store) : Slots := fun id =>
  match h.node id with
  | some (.allocated (.typed v)) => some v
  | _ => none

def Store.load (h : Store) : Observe := fun id =>
  match h.node id with
  | some (.allocated (.buffer size)) => size
  | _ => .detached

def Store.callable (h : Store) : Objects.Value → Bool
  | .object id => (h.node id).any Node.callable
  | _ => false

def Store.constructible (h : Store) : Objects.Value → Bool
  | .object id => (h.node id).any Node.constructible
  | _ => false

-- §23.2.6. The pinned helper binds TypedArray to
-- Object.getPrototypeOf(Int8Array). It is not a global intrinsic name.
def Store.typedArray (h : Store) : Option Objects.Value := do
  let .concrete .int8 ← h.node int8Id | none
  return .object abstractId

variable {h : Store} {i : ObjectId} {a : Allocation} {e : Entry}
  {site : Site} {key : String}

theorem preserved (h : Store) (old : i < cutoff) : h.node i = intrinsic i := by
  rw [Store.node,ite_eq_left old]

theorem method_node (h : Store) (found : resolve site key = some e) :
    h.node e.id = some (.method e) := by
  rw [Entry.id,preserved _ (Nat.add_lt_add_right (slot_lt (resolve_sound found).1) 3)]
  change (methodAt e.slot).map Node.method = _
  rw [resolved_method found];rfl

theorem method_flags (h : Store) (found : resolve site key = some e) :
    h.callable (.object e.id) = true ∧ h.constructible (.object e.id) = false := by
  rw [Store.callable,Store.constructible,method_node h found];exact ⟨rfl,rfl⟩

theorem harness_binding (h : Store) :
    h.typedArray = some (.object abstractId) ∧
    h.constructible (.object abstractId) = true ∧
    h.slots prototypeId = none := ⟨rfl,rfl,rfl⟩

private theorem new_end (xs : List Allocation) (a : Allocation) :
    select (xs ++ [a]) xs.length = some a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem old_index (xs : List Allocation) (a : Allocation) {n : Nat} (lt : n < xs.length) :
    select (xs ++ [a]) n = select xs n := by
  induction xs generalizing n with
  | nil => cases lt
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem fresh_node (h : Store) (a : Allocation) :
    (h.push a).node h.next = some (.allocated a) := by
  unfold Store.node Store.next
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
  change (select (h.objects ++ [a]) _).map Node.allocated = _
  rw [new_end]
  rfl

theorem previous (a : Allocation) (old : i < h.next) :
    (h.push a).node i = h.node i := by
  unfold Store.node
  split
  · rfl
  · rename_i ge
    have bound : i-cutoff < h.objects.length := by
      apply Nat.lt_of_add_lt_add_left
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt ge)]
      exact old
    change (select (h.objects ++ [a]) _).map Node.allocated = _
    rw [old_index _ _ bound]

theorem advances (h : Store) (a : Allocation) : (h.push a).next = h.next+1 := by
  rw [Store.next,Store.next,Store.push]
  dsimp only
  rw [List.length_append]
  rfl

theorem typed_slot (h : Store) (v : View) :
    (h.push (.typed v)).slots h.next = some v := by rw [Store.slots,fresh_node]

theorem no_alias (h : Store) (i offset size : Nat) :
    (h.push (.dataView i offset size)).slots h.next = none := by rw [Store.slots,fresh_node]

theorem allocation_buffer (h : Store) (n : Nat) :
    (h.push (.buffer (.live n))).load h.next = .live n := by rw [Store.load,fresh_node]

def Store.view (h : Store) (element : Element) (count : Nat) : View :=
  ⟨element,h.next,0,some count⟩

def Store.withBuffer (h : Store) (element : Element) (count : Nat) : Store :=
  h.push (.buffer (.live (count * element.bytes)))

def Store.withArray (h : Store) (element : Element) (count : Nat) : Store :=
  (h.withBuffer element count).push (.typed (h.view element count))

theorem array_valid (h : Store) (element : Element) (count : Nat) :
    let out := h.withArray element count
    let id := (h.withBuffer element count).next
    validate out.slots out.load (.object id) =
      .normal ⟨id,h.view element count,.live (count * element.bytes)⟩ := by
  dsimp only [Store.withArray,Store.withBuffer]
  have fits : (h.view element count).Fits (count * element.bytes) := by
    rw [fixed_iff (count := count) rfl]
    exact Nat.le_of_eq (Nat.zero_add _)
  refine accepted_iff.mpr ⟨_,_,_,rfl,typed_slot _ _,?_,fits,rfl⟩
  have older : h.next < (h.push (.buffer (.live (count * element.bytes)))).next := by
    rw [advances];exact Nat.lt_succ_self _
  dsimp only [Store.view]
  rw [Store.load,previous _ older,fresh_node]

end JsProof.Test262.TypedArrayBrands
