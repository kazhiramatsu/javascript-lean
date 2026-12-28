import ObjectRegExpExec
import ObjectRules

/-! ECMA-262 (2025) §§22.2.3.3 and B.2.4.1. The parser may leave
a pattern unclassified. Only an explicit rejection is a SyntaxError.
The ordinary lastIndex property is separate from the internal slots.
RegExp instances have an own data property there, so its strict write
cannot call a user setter. Conversion hooks can change the whole state. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRecompile
open Values (Text)
open RegExpExec (lastKey)

structure Slots (α : Type) where
  source : Text
  flags : Text
  matcher : α

structure Memory (α S : Type) where
  heap : Heap S
  slots : ObjectId → Option (Slots α)

inductive Decision (α : Type) where
  | valid (matcher : α)
  | invalid

inductive Exit where
  | returned (obj : ObjectId)
  | syntaxError
  | typeError
  | raised (value : Value)
  deriving DecidableEq, Repr

abbrev Reply (α S : Type) := Exit × Memory α S
abbrev Converted (α S : Type) := Completion Text × Memory α S

structure Runtime (α S : Type) where
  classify : Text → Text → Option (Decision α)
  coerce : Memory α S → Value → Option (Converted α S)
  call : Calls S

variable {α S : Type} {r : Runtime α S} {m : Memory α S}

def Memory.read (m : Memory α S) : Value → Option (Slots α)
  | .object i => m.slots i
  | _ => none

def Memory.install (m : Memory α S) (i : ObjectId) (p : Slots α) (h : Heap S) :
    Memory α S :=
  ⟨h,fun j => if j = i then some p else m.slots j⟩

theorem here (m : Memory α S) (i : ObjectId) (p : Slots α) (h : Heap S) :
    (m.install i p h).slots i = some p := ite_eq_left rfl

theorem other (m : Memory α S) (p : Slots α) (h : Heap S) (ne : j ≠ i) :
    (m.install i p h).slots j = m.slots j := ite_eq_right ne

def positiveZero : Value := .primitive (.number (.ofNat 0))

def status (i : ObjectId) : Completion Bool → Exit
  | .normal true => .returned i
  | .normal false | .typeError => .typeError
  | .throwValue x => .raised x

def write (r : Runtime α S) (m : Memory α S) (i : ObjectId) (p : Slots α) :
    Option (Reply α S) := do
  let (c,h) ← set r.call m.heap i lastKey positiveZero (.object i) 1
  return (status i c,m.install i p h)

def Written (r : Runtime α S) (m : Memory α S) (i : ObjectId) (p : Slots α)
    (out : Reply α S) :=
  ∃ c h, Set r.call m.heap i lastKey positiveZero (.object i) 1 (c,h) ∧
    out = (status i c,m.install i p h)

theorem write_iff : write r m i p = some out ↔ Written r m i p out := by
  unfold write
  constructor
  · cases e : set r.call m.heap i lastKey positiveZero (.object i) 1 with
    | none => intro eq;cases eq
    | some w =>
      rcases w with ⟨c,h⟩
      intro eq;cases eq
      exact ⟨c,h,set_iff.mpr e,rfl⟩
  · rintro ⟨c,h,s,eq⟩
    rw [set_iff.mp s,eq]
    rfl

theorem Written.committed (run : Written r m i p out) :
    out.2.slots i = some p ∧ ∀ j, j ≠ i → out.2.slots j = m.slots j := by
  obtain ⟨_,h,_,rfl⟩ := run
  exact ⟨here m i p h,fun _ ne => other m p h ne⟩

theorem readonly (p : Slots α)
    (denied : Set r.call m.heap i lastKey positiveZero (.object i) 1 (.normal false,m.heap)) :
    write r m i p = some (.typeError,m.install i p m.heap) :=
  write_iff.mpr ⟨_,_,denied,rfl⟩

def finish (r : Runtime α S) (m : Memory α S) (i : ObjectId) (s f : Text) :
    Option (Reply α S) :=
  match r.classify s f with
  | none => none
  | some .invalid => some (.syntaxError,m)
  | some (.valid matcher) => write r m i ⟨s,f,matcher⟩

inductive Finished (r : Runtime α S) (m : Memory α S) (i : ObjectId) (s f : Text) :
    Reply α S → Prop where
  | invalid : r.classify s f = some .invalid → Finished r m i s f (.syntaxError,m)
  | valid : r.classify s f = some (.valid p) → Written r m i ⟨s,f,p⟩ out →
      Finished r m i s f out

theorem finished_iff : finish r m i s f = some out ↔ Finished r m i s f out := by
  constructor
  · unfold finish
    cases mark : r.classify s f with
    | none => intro eq;cases eq
    | some d =>
      cases d with
      | invalid => intro eq;cases eq;exact .invalid mark
      | valid => exact fun run => .valid mark (write_iff.mp run)
  · intro done
    unfold finish
    cases done with
    | invalid bad => rw [bad]
    | valid good ran => rw [good];exact write_iff.mpr ran

end JsProof.Objects.RegExpRecompile
