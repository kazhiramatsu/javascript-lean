import ObjectBufferSlots

/-!
ECMA-262 2025 §25.1.3.3, §§25.1.6.8–9. Transfer of a live ArrayBuffer with
undefined detach key and successful host allocation. Length conversion is handled by
the caller. Every byte accessible through the destination is determined by this rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Move
open DataViews

inductive Method where
  | transfer | fixed
  deriving DecidableEq, Repr, Lean.ToExpr

def Method.name : Method → String
  | .transfer => "transfer"
  | .fixed => "transferToFixedLength"

def Method.keep (op : Method) (limit : Option Nat) :=
  match op with | .transfer => limit | .fixed => none

structure Result where
  source : Slots
  dest : Slots
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The successful branch after ToIndex. A failed guard has no success
claim here. The error client classifies pre-allocation failures separately. -/
def perform (op : Method) (n : Option Nat) (b : Slots) : Option Result := do
  let .array old cap := b | none
  let dest ← Slots.create false (n.getD old) (op.keep cap)
  let src ← b.detach
  return ⟨src,dest⟩

inductive Performed (op : Method) (n : Option Nat) : Slots → Result → Prop
  | copy : Slots.create false (n.getD old) (op.keep cap) = some dest →
      Performed op n (.array old cap) ⟨.detached cap,dest⟩

theorem performed_iff {op n b out} : perform op n b = some out ↔ Performed op n b out := by
  constructor
  · cases b with
    | array old cap =>
      dsimp only [perform]
      cases alloc : Slots.create false (n.getD old) (op.keep cap) with
      | none => intro h; cases h
      | some d => intro h; cases h; exact .copy alloc
    | _ => intro h; cases h
  · intro hit
    cases hit with
    | copy alloc => dsimp only [perform]; rw [alloc]; rfl

theorem Performed.detached {op n b r} (ok : Performed op n b r) :
    b.detach = some r.source ∧ r.source.limit = b.limit ∧ r.source.size = 0 ∧
    inspect .detached (some r.source) = .normal (flagValue true) := by
  cases ok; exact ⟨rfl,rfl,rfl,rfl⟩

theorem Performed.destination {op n b r} (ok : Performed op n b r) :
    r.dest = .array (n.getD b.size) (op.keep b.limit) ∧ r.dest.Valid ∧
    r.dest.ceiling = (op.keep b.limit).getD (n.getD b.size) := by
  cases ok with
  | copy alloc =>
    have props := created alloc
    rw [Slots.create] at alloc
    split at alloc
    · cases alloc; exact ⟨rfl,props.1,rfl⟩
    · cases alloc

/-- Source bytes behind a detached slot are unreachable. They are not
overwritten here. The fresh destination is zero outside the copied prefix. -/
def copied (src dst old next : Nat) (memory : Bytes) : Bytes := fun id i =>
  if id = dst then
    if i < min old next then memory src i else 0
  else memory id i

structure Copy (src dst old next : Nat) (h t : Bytes) : Prop where
  fresh : src ≠ dst
  frame : ∀ id, id ≠ dst → ∀ i, t id i = h id i
  retained : ∀ i, i < next → i < old → t dst i = h src i
  expanded : ∀ i, i < next → old ≤ i → t dst i = 0

theorem copy_bytes {src dst} (fresh : src ≠ dst) (old next : Nat) (h : Bytes) :
    Copy src dst old next h (copied src dst old next h) := by
  refine ⟨fresh,?_,?_,?_⟩
  · intro id diff i
    rw [copied,ite_eq_right diff]
  · intro i yes live
    have inside := Nat.lt_min.mpr ⟨live,yes⟩
    simp only [copied,ite_true,ite_eq_left inside]
  · intro i _ grow
    have outside := Nat.not_lt_of_ge (Nat.le_trans (Nat.min_le_left old next) grow)
    simp only [copied,ite_true,ite_eq_right outside]

theorem Copy.determined {src dst old next h t} (ok : Copy src dst old next h t)
    {i} (within : i < next) :
    t dst i = if i < old then h src i else 0 := by
  split
  next lt => exact ok.retained i within lt
  next ge => exact ok.expanded i within (Nat.le_of_not_lt ge)

theorem Copy.sameBytes {src dst old next h t u} (a : Copy src dst old next h t)
    (b : Copy src dst old next h u) {id i} (accessible : id ≠ dst ∨ i < next) :
    t id i = u id i := by
  by_cases fresh : id = dst
  · subst id
    have inside := accessible.resolve_left (fun diff => diff rfl)
    exact (a.determined inside).trans (b.determined inside).symm
  · exact (a.frame id fresh i).trans (b.frame id fresh i).symm

end JsProof.Objects.Buffers.Move
