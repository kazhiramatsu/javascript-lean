import Test262TypedArrayConcrete

/-! One concrete typed array sharing the live, resized or detached
state of its single underlying buffer. The concrete constructors
and prototypes occupy the previously reserved address range. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayStates
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayInstances

structure Layout where
  kind : Element
  offset : Nat
  count : Option Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def bufferId := firstFresh
def targetId := firstFresh + 1
def callbackId := firstFresh + 2
def firstId := firstFresh + 3
def secondId := firstFresh + 4

def target := Objects.Value.object targetId

def Layout.view (l : Layout) : View := ⟨l.kind,bufferId,l.offset,l.count⟩

def Layout.store (l : Layout) (cap : Capacity) : Store :=
  let h := (initial.push (.buffer cap)).push (.typed l.view)
  ((h.push .function).push .plain).push .plain

def Layout.record (l : Layout) (cap : Capacity) : Witness := ⟨targetId,l.view,cap⟩

theorem Layout.identities (l : Layout) (cap : Capacity) :
    (l.store cap).node bufferId = some (.allocated (.buffer cap)) ∧
    (l.store cap).node targetId = some (.allocated (.typed l.view)) ∧
    (l.store cap).node callbackId = some (.allocated .function) ∧
    (l.store cap).node firstId = some (.allocated .plain) ∧
    (l.store cap).node secondId = some (.allocated .plain) ∧
    address .prototype l.kind < bufferId ∧ bufferId < targetId :=
  ⟨rfl,rfl,rfl,rfl,rfl,(in_range _ _).2.1,by decide⟩

theorem Layout.receiver (l : Layout) (cap : Capacity) :
    read (l.store cap).slots target = some (targetId,l.view) ∧
    (l.store cap).load l.view.buffer = cap ∧
    witness (l.store cap).load targetId l.view = l.record cap :=
  ⟨rfl,rfl,rfl⟩

variable {l : Layout} {cap : Capacity} {n : Nat} {args : List V}

theorem live (fits : l.view.Fits n) :
    validate (l.store (.live n)).slots (l.store (.live n)).load target =
      .normal (l.record (.live n)) :=
  accepted_iff.mpr ⟨targetId,l.view,n,rfl,rfl,rfl,fits,rfl⟩

def Invalid (l : Layout) (cap : Capacity) : Prop := (l.record cap).outOfBounds = true

theorem detached (l : Layout) : Invalid l .detached := rfl

theorem invalid_iff :
    validate (l.store cap).slots (l.store cap).load target = .typeError ↔ Invalid l cap := by
  rw [rejected_iff]
  constructor
  · rintro (missing | ⟨i,v,hit,bad⟩)
    · rw [(l.receiver cap).1] at missing;cases missing
    · rw [(l.receiver cap).1] at hit
      cases hit
      exact bad
  · intro bad;exact .inr ⟨_,_,(l.receiver cap).1,bad⟩

theorem validate_first (invalid : Invalid l cap) :
    enter (l.store cap) target args .validate = some (.fail .bounds) :=
  rejected_bounds.mpr ⟨_,_,(l.receiver cap).1,invalid⟩

theorem sort_first (invalid : Invalid l cap)
    (ok : comparatorOK (l.store cap) args = true) :
    enter (l.store cap) target args .comparator = some (.fail .bounds) :=
  (comparison_valid ok).trans (validate_first invalid)

theorem post_getters (invalid : Invalid l cap) :
    enter (l.store cap) target args .buffer = some (.returned (.object bufferId)) ∧
    enter (l.store cap) target args .byteOffset = some (.returned (number 0)) ∧
    enter (l.store cap) target args .byteLength = some (.returned (number 0)) ∧
    enter (l.store cap) target args .length = some (.returned (number 0)) ∧
    enter (l.store cap) target args .tag = some (.returned (string l.kind.name)) :=
  getters_at_bounds (l.receiver cap).1 invalid

theorem invalid_get (bad : Invalid l cap) (g : Getter) :
    enter (l.store cap) target [] g.entry.route = some (.returned (match g with
      | .buffer => .object bufferId
      | .tag => string l.kind.name
      | _ => number 0)) := by
  obtain ⟨b,o,n,k,t⟩ := post_getters (args:=[]) bad
  cases g with
  | buffer => exact b
  | byteOffset => exact o
  | byteLength => exact n
  | length => exact k
  | tag => exact t

end JsProof.Test262.TypedArrayStates
