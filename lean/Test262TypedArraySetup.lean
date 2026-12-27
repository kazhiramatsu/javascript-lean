import Test262TypedArrayFactories

/-! Constructor and detachment. The bound keeps all lengths, offsets,
factory multiplications and allocation requests exactly representable.
A region has an explicit length even over a resizable buffer. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArraySetup
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayInstances TypedArrayStates

inductive Request where
  | direct (n : Nat)
  | via (n : Nat)
  | region (n offset size : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Request.selection : Request → Selection
  | .region .. => .buffers
  | _ => .mutable

def Request.chosen (factory : Factory) : Request → Factory
  | .direct _ => .passthrough
  | _ => factory

def Request.count : Request → Nat
  | .direct n | .via n | .region n .. => n

def Request.capacity (q : Request) (kind : Element) := q.count * kind.bytes

def Request.offset : Request → Nat
  | .region _ off _ => off
  | _ => 0

def Request.size (f : Factory) : Request → Option Nat
  | .region _ _ count => some count
  | .direct n => some n
  | .via n => if tracks f then none else some n

def Request.layout (q : Request) (kind : Element) (f : Factory) : Layout :=
  ⟨kind,q.offset,q.size f⟩

def Request.ok (q : Request) (kind : Element) : Bool :=
  decide (q.count ≤ 4096) && match q with
  | .region n off size => decide (off % kind.bytes = 0 ∧ off + size * kind.bytes ≤ n * kind.bytes)
  | _ => true

variable {q : Request} {kind : Element} {f : Factory} {flags : Features}

theorem bounded (ok : q.ok kind = true) : q.capacity kind * 2 ≤ 65536 := by
  have size := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  have limit : kind.bytes ≤ 8 := by cases kind <;> decide
  exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul size limit)

theorem aligned (ok : q.ok kind = true) : q.offset % kind.bytes = 0 := by
  cases q with
  | region n off size =>
    have h := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2
    exact h.1
  | _ => exact Nat.zero_mod _

theorem in_bounds (ok : q.ok kind = true) (f : Factory) :
    (q.layout kind f).view.Fits (q.capacity kind) := by
  cases q with
  | region n off size =>
    have h := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2
    exact (fixed_iff (count := size) rfl).mpr h.2
  | direct n =>
    apply (fixed_iff (count := n) rfl).mpr
    exact Nat.le_of_eq (Nat.zero_add _)
  | via n =>
    cases auto : tracks f
    · apply (fixed_iff (count := n) ?_).mpr
      · exact Nat.le_of_eq (Nat.zero_add _)
      · change (if tracks f then none else some n) = _
        rw [auto];rfl
    · apply (tracking_iff ?_).mpr
      · exact Nat.zero_le _
      · change (if tracks f then none else some n) = _
        rw [auto];rfl

structure Built (q : Request) (kind : Element) (f : Factory) : Prop where
  selected : f ≠ .immutable ∧ (q.selection = .buffers → f = .buffer ∨ tracks f = true)
  size : q.capacity kind * 2 ≤ 65536
  final : perform (plan (q.capacity kind) (q.chosen f)) ⟨0,0⟩ =
    some ⟨q.capacity kind,maximum (q.capacity kind) (q.chosen f)⟩
  constructible : (Node.concrete kind).constructible = true
  prototype : PrototypeRead kind (address .prototype kind)
  alignment : q.offset % kind.bytes = 0
  validated :
    let cap := Capacity.live (q.capacity kind)
    let l := q.layout kind f
    validate (l.store cap).slots (l.store cap).load target = .normal (l.record cap)

theorem built (ok : q.ok kind = true) (mem : f ∈ factories q.selection flags) :
    Built q kind f := by
  have s := selected_mutable mem
  refine ⟨s,bounded ok,sized _ _ ?_,rfl,prototype_read _,aligned ok,live (in_bounds ok f)⟩
  cases q with
  | direct _ => intro bad;cases bad
  | _ => exact s.1

-- Host operation on the actual .buffer read from this branded view.
-- It cannot replace the view, its type, or the backing object identity.
structure Detached (l : Layout) (bytes : Nat) : Prop where
  readBuffer : enter (l.store (.live bytes)) target [] Getter.buffer.entry.route =
    some (.returned (.object bufferId))
  before : (l.store (.live bytes)).node bufferId = some (.allocated (.buffer (.live bytes)))
  after : (l.store .detached).node bufferId = some (.allocated (.buffer .detached))
  sameView : (l.store (.live bytes)).node targetId =
    (l.store .detached).node targetId
  invalid : Invalid l .detached

theorem detach (l : Layout) (bytes : Nat) : Detached l bytes :=
  ⟨rfl,rfl,rfl,rfl,detached _⟩

end JsProof.Test262.TypedArraySetup
