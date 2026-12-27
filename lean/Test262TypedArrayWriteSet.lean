import Test262TypedArrayWriteElement

/-! ECMA-262 (2025) §10.4.5.6. For a distinct receiver a missing
numeric index succeeds without coercion. A present numeric index
uses OrdinarySetWithOwnDescriptor and passes the original value
through. The distinct receiver projection is ordinary or primitive. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects
open TypedArrayIndex (Classified Valid)
open Values (Number)

variable {S : Type}

def lift (s : State S) (out : Objects.Outcome S Bool) : Outcome S Bool :=
  (out.1,{s with heap := out.2})

def setAt (hook : Primitive S) (call : Calls S) (c : Layout) (s : State S)
    (key : Key) (n : Number) (v receiver : Objects.Value) : Option (Outcome S Bool) :=
  if receiver = .object c.id then put hook c s n v
  else match (c.snapshot s).descriptor n with
    | none => some (.normal true,s)
    | some d => (writeDescriptor call s.heap key v receiver (some d)).map (lift s)

inductive SetAt (hook : Primitive S) (call : Calls S) (c : Layout) (s : State S)
    (key : Key) (n : Number) (v receiver : Objects.Value) : Outcome S Bool → Prop where
  | same : receiver = .object c.id → ElementWrite hook c s n v out →
      SetAt hook call c s key n v receiver out
  | invalid : receiver ≠ .object c.id → (∀ i, ¬Valid (c.record s) n i) →
      SetAt hook call c s key n v receiver (.normal true,s)
  | other : receiver ≠ .object c.id → Valid (c.record s) n i →
      Write call s.heap key v receiver (some (.fresh ((c.snapshot s).value i))) out →
      SetAt hook call c s key n v receiver (lift s out)

variable {hook : Primitive S} {call : Calls S} {c : Layout} {s : State S}
  {key : Key} {n : Number} {v receiver : Objects.Value} {out : Outcome S Bool}

theorem setAt_iff : setAt hook call c s key n v receiver = some out ↔
    SetAt hook call c s key n v receiver out := by
  rw [setAt]
  constructor
  · intro ok
    by_cases same : receiver = .object c.id
    · rw [ite_eq_left same] at ok
      exact .same same (put_iff.mp ok)
    rw [ite_eq_right same] at ok
    cases desc : (c.snapshot s).descriptor n with
    | none =>
      rw [desc] at ok;cases ok
      exact .invalid same (TypedArrayIndex.absent_iff.mp desc)
    | some d =>
      rw [desc] at ok;dsimp only at ok
      obtain ⟨i,valid,rfl⟩ := TypedArrayIndex.descriptor_iff.mp desc
      cases result : writeDescriptor call s.heap key v receiver
          (some (.fresh ((c.snapshot s).value i))) with
      | none => rw [result] at ok;cases ok
      | some effect =>
        rw [result] at ok
        cases ok
        exact .other same valid (write_iff.mpr result)
  · intro ok
    cases ok with
    | same equal done => rw [ite_eq_left equal];exact put_iff.mpr done
    | invalid ne missing =>
      have absent : (c.snapshot s).descriptor n = none := TypedArrayIndex.absent_iff.mpr missing
      rw [ite_eq_right ne,absent]
    | other ne valid effect =>
      have data := TypedArrayIndex.descriptor_iff (a := c.snapshot s) |>.mpr ⟨_,valid,rfl⟩
      rw [ite_eq_right ne,data];dsimp only;rw [write_iff.mp effect];rfl

def setIndexed (hook : Primitive S) (call : Calls S) (c : Layout) (s : State S)
    (key : Key) (v receiver : Objects.Value) : Option (Outcome S Bool) := do
  let .numeric n ← TypedArrayIndex.route key | none
  setAt hook call c s key n v receiver

theorem indexed_iff : setIndexed hook call c s key v receiver = some out ↔
    ∃ n, Classified key (.numeric n) ∧ SetAt hook call c s key n v receiver out := by
  constructor
  · intro done
    obtain ⟨kind,found,effect⟩ := Assign.bind_some_iff.mp done
    cases kind with
    | ordinary => cases effect
    | numeric n => exact ⟨n,TypedArrayIndex.classified_iff.mp found,setAt_iff.mp effect⟩
  · rintro ⟨n,tag,effect⟩
    rw [setIndexed,tag.run]
    exact setAt_iff.mpr effect

theorem detached_other (off : s.capacity = .detached)
    (tag : Classified key (.numeric n)) (ne : receiver ≠ .object c.id)
    (hook : Primitive S) (call : Calls S) (v : Objects.Value) :
    setIndexed hook call c s key v receiver = some (.normal true,s) := by
  have absent := (c.snapshot s).detached off n
  exact indexed_iff.mpr ⟨n,tag,.invalid ne (TypedArrayIndex.absent_iff.mp absent)⟩

end JsProof.Test262.TypedArrayWrite
