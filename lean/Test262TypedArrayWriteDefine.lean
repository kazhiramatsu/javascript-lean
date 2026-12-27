import Test262TypedArrayWriteElement
import ObjectDefineOwn

/-! ECMA-262 (2025) §10.4.5.4. Defining a
property first checks index validity and descriptor restrictions.
Only successful checks can reach the value conversion or write. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects
open Objects.Properties (Fields)
open TypedArrayIndex (Classified Valid)
open Values (Number)

def permits (d : Fields) :=
  d.configurable.getD true && d.enumerable.getD true && !d.accessor && d.writable.getD true

structure Eligible (d : Fields) : Prop where
  configurable : d.configurable.getD true = true
  enumerable : d.enumerable.getD true = true
  data : d.accessor = false
  writable : d.writable.getD true = true

theorem eligible_iff : permits d = true ↔ Eligible d := by
  simp only [permits,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.configurable,h.enumerable⟩,h.data⟩,h.writable⟩⟩

variable {S : Type}

def defineAt (hook : Primitive S) (c : Layout) (s : State S) (n : Number)
    (d : Fields) : Option (Outcome S Bool) :=
  match position (c.record s) n with
  | none => some (.normal false,s)
  | some _ =>
    if permits d then
      match d.value with
      | none => some (.normal true,s)
      | some v => put hook c s n v
    else some (.normal false,s)

inductive DefineAt (hook : Primitive S) (c : Layout) (s : State S)
    (n : Number) (d : Fields) : Outcome S Bool → Prop where
  | invalid : (∀ i, ¬Valid (c.record s) n i) → DefineAt hook c s n d (.normal false,s)
  | denied : Valid (c.record s) n i → permits d = false → DefineAt hook c s n d (.normal false,s)
  | empty : Valid (c.record s) n i → Eligible d → d.value = none →
      DefineAt hook c s n d (.normal true,s)
  | value : Valid (c.record s) n i → Eligible d → d.value = some v → ElementWrite hook c s n v out →
      DefineAt hook c s n d out

variable {hook : Primitive S} {c : Layout} {s : State S} {n : Number}
  {key : Key} {d : Fields} {out : Outcome S Bool}

theorem defineAt_iff : defineAt hook c s n d = some out ↔ DefineAt hook c s n d out := by
  rw [defineAt]
  constructor
  · intro ok
    cases found : position (c.record s) n with
    | none =>
      rw [found] at ok;cases ok
      exact .invalid (invalid_iff.mp found)
    | some i =>
      have valid := position_iff.mp found
      rw [found] at ok
      cases permit : permits d with
      | false => rw [permit] at ok;cases ok;exact .denied valid permit
      | true =>
        rw [ite_eq_left permit] at ok
        cases value : d.value with
        | none =>
          rw [value] at ok;cases ok
          exact .empty valid (eligible_iff.mp permit) value
        | some v =>
          rw [value] at ok
          exact .value valid (eligible_iff.mp permit) value (put_iff.mp ok)
  · intro ok
    cases ok with
    | invalid bad => rw [invalid_iff.mpr bad]
    | denied valid no => rw [position_iff.mpr valid,no];rfl
    | empty valid allowed empty =>
      rw [position_iff.mpr valid,ite_eq_left (eligible_iff.mpr allowed),empty]
    | value valid allowed got assigned =>
      rw [position_iff.mpr valid,ite_eq_left (eligible_iff.mpr allowed),got]
      exact put_iff.mpr assigned

def defineIndexed (hook : Primitive S) (c : Layout) (s : State S) (key : Key)
    (d : Fields) : Option (Outcome S Bool) := do
  let .numeric n ← TypedArrayIndex.route key | none
  defineAt hook c s n d

theorem define_iff : defineIndexed hook c s key d = some out ↔
    ∃ n, Classified key (.numeric n) ∧ DefineAt hook c s n d out := by
  constructor
  · intro ok
    obtain ⟨r,found,done⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | ordinary => cases done
    | numeric n => exact ⟨n,TypedArrayIndex.classified_iff.mp found,defineAt_iff.mp done⟩
  · rintro ⟨n,tag,step⟩
    rw [defineIndexed,tag.run]
    exact defineAt_iff.mpr step

theorem define_detached (off : s.capacity = .detached)
    (tag : Classified key (.numeric n)) (hook : Primitive S) (c : Layout) (d : Fields) :
    defineIndexed hook c s key d = some (.normal false,s) := by
  have absent := (c.snapshot s).detached off n
  exact define_iff.mpr ⟨n,tag,.invalid (TypedArrayIndex.absent_iff.mp absent)⟩

theorem rejected (denied : DefineAt hook c s n d (.normal false,t)) : t = s := by
  cases denied with
  | invalid | denied => rfl
  | value _ _ _ effect => cases effect

def orThrow (target : ObjectId) : Objects.Completion Bool → Objects.Completion Objects.Value
  | .normal false => .typeError
  | .normal true => .normal (.object target)
  | .typeError => .typeError
  | .throwValue x => .throwValue x

theorem invalid_definition (missing : ∀ i, ¬Valid (c.record s) n i)
    (hook : Primitive S) (d : Fields) :
    defineAt hook c s n d = some (.normal false,s) ∧ orThrow c.id (.normal false) = .typeError :=
  ⟨defineAt_iff.mpr (.invalid missing),rfl⟩

end JsProof.Test262.TypedArrayWrite
