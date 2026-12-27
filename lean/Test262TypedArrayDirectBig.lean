import Test262TypedArrayDirectReceiver

/-! Replay a sequence of BigInt stores through actual byte writes.
Each row selects an independent input index, writes element zero,
then reads that element through its own data descriptor. The proof
threads the backing bytes through all rows for either byte order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayDirectWrite
open Objects TypedArrays
open TypedArrayWrite (State Layout Mutation Sent)
open TypedArrayIndex (Valid)
open TypedArrayStates (targetId target)

structure Row where
  source : Nat
  expected : Int
  deriving Repr, Lean.ToExpr

structure Series where
  signed : Bool
  values : List Int
  rows : List Row
  deriving Repr, Lean.ToExpr

def Series.kind (p : Series) : Element := if p.signed then .bigInt64 else .bigUint64

def Series.view (p : Series) (little : Bool) := layout p.kind 1 little

def Series.initial (p : Series) := empty p.kind 1 (Heap.mk [] ())

def item : List Int → Nat → Option Int
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => item xs n

def Series.test (p : Series) (r : Row) :=
  match item p.values r.source with
  | none => false
  | some value => ByteConversions.compare (TypedArrayResize.format p.kind)
      (TypedArrayIndex.converted p.kind (.big value)) (.big r.expected)

def Series.run (p : Series) := p.rows.all p.test

def firstKey : Key := .string [48]

theorem classified : TypedArrayIndex.Classified firstKey (.numeric .posZero) :=
  TypedArrayIndex.classified_iff.mp (by decide +kernel)

variable {p : Series} {little : Bool} {s t : State Unit} {r : Row} {rows : List Row}

def Active (p : Series) (little : Bool) (s : State Unit) :=
  Valid ((p.view little).record s) .posZero 0

theorem Series.active (p : Series) (little : Bool) : Active p little p.initial := by
  apply TypedArrayWrite.position_iff.mp
  unfold Series.view Series.initial kind
  cases p.signed <;> rfl

theorem Series.validated (p : Series) : Validated p.kind 1 := by
  apply TypedArrayDirectWrite.validated
  unfold kind
  cases p.signed <;> rfl

structure Wrote (p : Series) (little : Bool) (s : State Unit) (r : Row)
    (value : Int) (t : State Unit) : Prop where
  select : item p.values r.source = some value
  typed : Mutation (p.view little) s .posZero (.big value) t
  dispatch : ∀ (hook : TypedArrayWrite.Primitive Unit) (call : Calls Unit),
    Sent hook call (p.view little) s 1 targetId firstKey (.primitive (.big value)) target (.normal true,t)
  read : ((p.view little).snapshot t).value 0 = .primitive (.big r.expected)
  own : ((p.view little).snapshot t).descriptor .posZero =
    some (.fresh (.primitive (.big r.expected)))

theorem row_iff (live : Active p little s) :
    p.test r = true ↔ ∃ value t, Wrote p little s r value t := by
  rw [Series.test]
  constructor
  · intro test
    cases lookup : item p.values r.source with
    | none => rw [lookup] at test;cases test
    | some value =>
      rw [lookup] at test
      have code := ByteConversions.compare_iff.mp test
      obtain ⟨word,nan,encoded,_⟩ := ByteConversions.compare_iff.mp test
      have effect : Mutation (p.view little) s .posZero (.big value)
          (TypedArrayWrite.write (p.view little) s 0 word) := .hit live encoded
      refine ⟨value,_,lookup,effect,?_,(effect.readback live).mpr code,effect.descriptor live code⟩
      intro hook call
      refine ⟨.here,_,classified,.same rfl (.done (.scalar rfl ?_) effect)⟩
      unfold Series.view Series.kind
      cases p.signed <;> rfl
  · rintro ⟨value,t,w⟩
    rw [w.select]
    exact ByteConversions.compare_iff.mpr ((w.typed.readback live).mp w.read)

inductive Replay (p : Series) (little : Bool) : State Unit → List Row → State Unit → Prop where
  | nil {s : State Unit} : Replay p little s [] s
  | next {s t : State Unit} {r : Row} : Wrote p little s r value t → Replay p little t rest u → Replay p little s (r :: rest) u

theorem replay_iff (live : Active p little s) :
    rows.all p.test = true ↔ ∃ t, Replay p little s rows t := by
  induction rows generalizing s with
  | nil => exact ⟨fun _ => ⟨s,.nil⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,row_iff live]
    constructor
    · rintro ⟨⟨value,t,first⟩,later⟩
      obtain ⟨u,tail⟩ := (ih (first.typed.kept live)).mp later
      exact ⟨u,.next first tail⟩
    · rintro ⟨u,trace⟩
      cases trace with
      | next first tail => exact ⟨⟨_,_,first⟩,(ih (first.typed.kept live)).mpr ⟨u,tail⟩⟩

def Series.Passed (p : Series) (little : Bool) :=
  Validated p.kind 1 ∧ ∃ t, Replay p little p.initial p.rows t

theorem Series.run_iff (p : Series) (little : Bool) : p.run = true ↔ p.Passed little :=
  ⟨fun ok => ⟨p.validated,(replay_iff (p.active little)).mp ok⟩,
    fun ok => (replay_iff (p.active little)).mpr ok.2⟩

end JsProof.Test262.TypedArrayDirectWrite
