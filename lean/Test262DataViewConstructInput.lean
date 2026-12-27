import Test262DataViewConstructState

/-! The only effectful offset object has a callable own valueOf
method returning a natural number. The lookup and the method call
are checked in the same heap as the later prototype read. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConstruct
open Objects DataViews Construction

def indexed (n : Nat) (h : State) : Except DataViews.Error Nat × State :=
  (toIndex (Values.Number.ofNat n),h)

def offsetIndex (p : Program) (resources : Bool) : Conversion State Nat := fun h =>
  if p.viaObject then
    let call := dispatch p resources
    match Objects.get call h offsetObject valueKey (.object offsetObject) 1 with
    | some (.normal (.object fn),t) =>
      match call fn (.object offsetObject) [] t with
      | (.normal (.primitive (.number n)),u) => (toIndex n,u)
      | (_,u) => (.error .typeError,u)
    | _ => (.error .typeError,h)
  else indexed p.offset h

def observe (h : State) : TypedArrays.Observe := fun id =>
  if id = buffer ∧ h.extra.detached = false then .live h.extra.block.size else .detached

def input (p : Program) (resources : Bool) : Input State :=
  ⟨true,some buffer,!p.variableLength,offsetIndex p resources,p.count.map indexed,observe⟩

def Program.prepared (p : Program) : State :=
  projection (installed p.target) {p.start with called := p.viaObject}

def Program.plan (p : Program) : Candidate :=
  let len := match p.count with
    | some n => some n
    | none => implicitLength (!p.variableLength) p.initial p.offset
  ⟨⟨buffer,p.offset,len⟩,p.initial,p.count.isSome⟩

theorem sizes {p : Program} (ok : p.valid = true) :
    p.initial ≤ p.maximum ∧ p.maximum ≤ 4096 ∧ p.offset ≤ 4096 ∧ p.count.getD 0 ≤ 4096 :=
  of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2

theorem conversion_get (p : Program) (resources : Bool) :
    let call := dispatch p resources
    Get call p.heap offsetObject valueKey (.object offsetObject) 1
      (.normal (.object conversion),p.heap) ∧
    call conversion (.object offsetObject) [] p.heap =
      (.normal (.primitive (.number (Values.Number.ofNat p.offset))),
        {p.heap with extra := {p.start with called := true}}) :=
  ⟨get_iff.mpr rfl,rfl⟩

theorem offset_converted {p : Program} (ok : p.valid = true) (resources : Bool) :
    (input p resources).offset p.heap = (.ok p.offset,p.prepared) := by
  change offsetIndex p resources p.heap = _
  rw [offsetIndex,Program.prepared]
  have small := DataViewResize.exact_index (sizes ok).2.2.1
  cases p.viaObject with
  | false => change indexed _ _ = _;rw [indexed,small];rfl
  | true =>
    change (toIndex (Values.Number.ofNat p.offset),
      {p.heap with extra := {p.start with called := true}}) = _
    rw [small];rfl

theorem converted_length {p : Program} (ok : p.valid = true)
    (n : Nat) (count : p.count = some n) (h : State) : indexed n h = (.ok n,h) := by
  have small := (sizes ok).2.2.2
  rw [count] at small
  rw [indexed,DataViewResize.exact_index (n := n) small]

def Program.range (p : Program) := p.offset + p.count.getD 0

theorem before_getter {p : Program} (ok : p.valid = true) (resources : Bool)
    (fits : p.range ≤ p.initial) :
    Begins (input p resources) p.heap (.ok p.plan,p.prepared) := by
  have low : p.offset ≤ p.initial := Nat.le_trans (Nat.le_add_right _ _) fits
  apply Begins.checked (buf := buffer) rfl rfl (offset_converted ok resources) rfl low
  rw [Program.plan]
  cases count : p.count with
  | none =>
    apply Extent.omitted
    change p.count.map indexed = _
    rw [count];rfl
  | some n =>
    rw [Program.range,count] at fits
    apply Extent.supplied _ (converted_length ok n count p.prepared) fits
    change p.count.map indexed = _
    rw [count];rfl

theorem initial_offset {p : Program} (ok : p.valid = true) (resources : Bool)
    (bad : p.initial < p.offset) (create : Allocate State) :
    run (input p resources) create p.heap = (.error .initialOffset,p.prepared) :=
  before_prototype (.excess (buf := buffer) rfl rfl (offset_converted ok resources) rfl bad) _

theorem initial_count {p : Program} (ok : p.valid = true) (resources : Bool)
    (low : p.offset ≤ p.initial) (bad : p.initial < p.range) (create : Allocate State) :
    run (input p resources) create p.heap = (.error .initialLength,p.prepared) := by
  apply before_prototype
  apply Begins.checked (buf := buffer) rfl rfl (offset_converted ok resources) rfl low
  rw [Program.range] at bad
  cases count : p.count with
  | none => rw [count] at bad;exact False.elim (Nat.not_lt_of_ge low bad)
  | some n =>
    rw [count] at bad
    apply Extent.excess _ (converted_length ok n count p.prepared) bad
    change p.count.map indexed = _
    rw [count];rfl

end JsProof.Test262.DataViewConstruct
