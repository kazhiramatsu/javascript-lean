import Test262TypedArrayIndexFill
import Test262TypedArraySetup

/-! Prepare a live view for the pinned constructor helper. The factory
projection describes extent and resize steps. Dense contents are
checked separately using the actual final element type and byte order.
No backing block is accessible to another agent. Optional detachment
is performed only after successful construction. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects TypedArrays DataViews
open TypedArrayFamily (Family Features Factory)
open TypedArraySetup (Request Built Detached)
open ByteConversions (Column atIndex)

structure Sample where
  family : Family
  via : Bool
  shared : Bool
  detached : Bool
  cells : Column
  deriving Repr, Lean.ToExpr

def Sample.request (s : Sample) : Request :=
  if s.via then .via s.cells.length else .direct s.cells.length

def Sample.kinds (s : Sample) := s.family.elements true

def Sample.options (s : Sample) (flags : Features) : List Factory :=
  if s.via then TypedArraySetup.factories .mutable flags else flags.direct

def Sample.record (s : Sample) (kind : Element) (f : Factory) : Witness :=
  (s.request.layout kind f).record (.live (s.request.capacity kind))

def Sample.snapshot (s : Sample) (kind : Element) (f : Factory) (little : Bool)
    (bytes : Bytes) : Snapshot :=
  let w := s.record kind f
  ⟨if s.detached then {w with capacity := .detached} else w,little,bytes⟩

def Sample.check (s : Sample) :=
  (!(s.shared && (s.detached || s.via))) &&
  s.kinds.all fun k => s.request.ok k && s.cells.all (exactCell k)

variable {s : Sample} {k : Element} {f : Factory} {flags : Features}

theorem chosen (seen : f ∈ s.options flags) :
    f ∈ TypedArraySetup.factories s.request.selection flags := by
  rw [Sample.options] at seen
  rw [Sample.request]
  cases flag : s.via with
  | true => rw [flag] at seen;exact seen
  | false =>
    rw [flag,flags.only_passthrough] at seen
    change f ∈ [.passthrough] at seen
    cases seen with
    | head =>
      obtain ⟨a,b,c⟩ := flags
      cases a <;> cases b <;> cases c <;> exact .head _
    | tail _ missing => cases missing

theorem length (ok : s.request.ok k = true) (f : Factory) :
    (s.record k f).length = some s.cells.length := by
  rw [Sample.record,TypedArrayStates.Layout.record,
    live_length (TypedArraySetup.in_bounds ok f)]
  change some ((s.request.size f).getD
    ((s.request.capacity k - s.request.offset) / k.bytes)) = _
  rw [Sample.request]
  cases s.via with
  | false => rfl
  | true =>
    change some ((if TypedArraySetup.tracks f then none else some s.cells.length).getD
      ((s.cells.length*k.bytes - 0) / k.bytes)) = _
    rw [Nat.sub_zero,Nat.mul_div_cancel _ k.positive]
    cases TypedArraySetup.tracks f <;> rfl

structure Prepared (s : Sample) (k : Element) (f : Factory) (little : Bool)
    (mem : Bytes) : Prop where
  allocated : Built s.request k f
  length : (s.record k f).length = some s.cells.length
  initialized : Filled (s.record k f) little 0 s.cells zeros mem
  host : s.detached = true → Detached (s.request.layout k f) (s.request.capacity k)
  isolated : s.shared = true → s.detached = false ∧ s.via = false

theorem prepared (ok : s.check = true) (chosenKind : k ∈ s.family.elements half)
    (selected : f ∈ s.options flags) (little : Bool) :
    ∃ mem, Prepared s k f little mem := by
  rw [Sample.check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have supported := ((s.family.admitted k half).mp chosenKind).1
  have inList : k ∈ s.kinds := (s.family.admitted k true).mpr ⟨supported,.inl rfl⟩
  have checked := (Values.checked_all _ _).mp ok.2 k inList
  obtain ⟨size,cells⟩ := Bool.and_eq_true _ _ |>.mp checked
  obtain ⟨mem,init⟩ := fill (w := s.record k f) cells little 0 zeros
  refine ⟨mem,TypedArraySetup.built size (chosen selected),length size f,init,
    fun _ => TypedArraySetup.detach _ _,?_⟩
  intro shared
  have rule := ok.1
  rw [shared,Bool.true_and,Bool.or_eq_false_iff] at rule
  exact rule

theorem Prepared.liveValue {little : Bool} {mem : Bytes}
    (ok : Prepared s k f little mem) (live : s.detached = false)
    (i : Nat) (present : atIndex s.cells i = some x) :
    (s.snapshot k f little mem).value i = .primitive x := by
  have before := ok.initialized.read present
  rw [Nat.zero_add] at before
  rw [Sample.snapshot,live]
  exact before

end JsProof.Test262.TypedArrayIndex
