import Test262TypedArrayOrdinaryReplay

/-! ECMA-262 (2025) §§10.1.10.1, 10.4.5.7, 13.5.1.2.
The internal method returns a Boolean. Strictness belongs to the
delete expression. No read of the property's value or getter occurs. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects
open Values (Number)
open TypedArrayIndex (Snapshot Classified Valid Sample Prepared)
open TypedArrayOrdinary (Store)

def completion (strict removed : Bool) : Objects.Completion Bool :=
  if removed then .normal true else if strict then .typeError else .normal false

def removeAt (elements : Number → Option Descriptor) (h : Store) (key : Key) :
    Option (Bool × Store) := do
  match ← TypedArrayIndex.route key with
  | .numeric n => return ((elements n).isNone,h)
  | .ordinary =>
    let o ← h.node 0
    match o.own key with
    | none => return (true,h)
    | some d =>
      if d.configurable then return (true,h.setNode 0 (o.erase key))
      else return (false,h)

inductive Removal (a : Snapshot) (h : Store) (key : Key) : Bool → Store → Prop where
  | valid : Classified key (.numeric n) → Valid a.record n i → Removal a h key false h
  | invalid : Classified key (.numeric n) → (∀ i, ¬Valid a.record n i) → Removal a h key true h
  | missing : Classified key .ordinary → h.node 0 = some o → o.own key = none →
      Removal a h key true h
  | configurable : Classified key .ordinary → h.node 0 = some o →
      o.own key = some d → d.configurable = true → Removal a h key true (h.setNode 0 (o.erase key))
  | locked : Classified key .ordinary → h.node 0 = some o →
      o.own key = some d → d.configurable = false → Removal a h key false h

variable {a : Snapshot} {key : Key} {h t : Store} {yes : Bool}

theorem Removal.run (ok : Removal a h key yes t) :
    removeAt a.descriptor h key = some (yes,t) := by
  cases ok with
  | valid kind allowed =>
    have entry := TypedArrayIndex.descriptor_iff (a := a) |>.mpr ⟨_,allowed,rfl⟩
    rw [removeAt,kind.run]
    dsimp only [Bind.bind,Option.bind]
    rw [entry];rfl
  | invalid kind denied =>
    rw [removeAt,kind.run]
    dsimp only [Bind.bind,Option.bind]
    rw [TypedArrayIndex.absent_iff.mpr denied];rfl
  | missing kind node absent =>
    rw [removeAt,kind.run,node]
    dsimp only [Bind.bind,Option.bind]
    rw [absent];rfl
  | configurable kind node entry free =>
    rw [removeAt,kind.run,node]
    dsimp only [Bind.bind,Option.bind]
    rw [entry];dsimp only;rw [free];rfl
  | locked kind node entry blocked =>
    rw [removeAt,kind.run,node]
    dsimp only [Bind.bind,Option.bind]
    rw [entry];dsimp only;rw [blocked];rfl

theorem removal_iff : removeAt a.descriptor h key = some (yes,t) ↔ Removal a h key yes t := by
  refine ⟨?_,Removal.run⟩
  intro ok
  obtain ⟨kind,tag,next⟩ := Assign.bind_some_iff.mp ok
  have route := TypedArrayIndex.classified_iff.mp tag
  cases kind with
  | numeric n =>
    change some ((a.descriptor n).isNone,h) = some (yes,t) at next
    cases found : a.descriptor n with
    | none =>
      rw [found] at next;cases next
      exact .invalid route (TypedArrayIndex.absent_iff.mp found)
    | some d =>
      rw [found] at next;cases next
      obtain ⟨_,valid,_⟩ := TypedArrayIndex.descriptor_iff.mp found
      exact .valid route valid
  | ordinary =>
    obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp next
    cases entry : o.own key with
    | none =>
      rw [entry] at done;cases done
      exact .missing route node entry
    | some d =>
      rw [entry] at done
      dsimp only at done
      cases free : d.configurable with
      | true =>
        rw [free] at done;cases done
        exact .configurable route node entry free
      | false =>
        rw [free] at done;cases done
        exact .locked route node entry free

theorem Removal.deterministic (one : Removal a h key yes t) (two : Removal a h key b u) :
    (yes,t) = (b,u) := Option.some.inj (one.run.symm.trans two.run)

theorem valid (tag : Classified key (.numeric n)) (ok : Valid a.record n i) (h : Store) :
    a.descriptor n = some (.fresh (a.value i)) ∧ Removal a h key false h ∧
    completion true false = .typeError ∧ completion false false = .normal false :=
  ⟨TypedArrayIndex.descriptor_iff.mpr ⟨i,ok,rfl⟩,.valid tag ok,rfl,rfl⟩

theorem detached (tag : Classified key (.numeric n)) (off : a.record.capacity = .detached)
    (h : Store) : Removal a h key true h :=
  .invalid tag (TypedArrayIndex.absent_iff.mp (a.detached off n))

theorem minus_zero (a : Snapshot) (h : Store) :
    Removal a h (.string TypedArrayIndex.minusZero) true h :=
  .invalid .minus (TypedArrayIndex.absent_iff.mp a.minus)

theorem prepared_iff {s : Sample} {k f little mem}
    (ready : Prepared s k f little mem) :
    removeAt s.descriptor h key = some (yes,t) ↔ Removal (s.snapshot k f little mem) h key yes t := by
  rw [← removal_iff,removeAt,removeAt]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some kind =>
    cases kind with
    | ordinary => rfl
    | numeric n =>
      dsimp only [Bind.bind,Option.bind]
      rw [ready.matches n]

end JsProof.Test262.TypedArrayDelete
