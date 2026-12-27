import Test262ForOfTypedLoop

/-!
An accepted list-level trace has a corresponding sequence of
TypedArrayGetElement and TypedArraySetElement operations. Every actual
buffer read equals the first expected value before the four-variable
shift. The final buffer preserves every byte of other objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Typed
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Fixed SetRead)
open ByteConversions (Field)
open TypedArrayConversion (element signature)
open TypedArrayInstances (initial)

structure Queue where
  first : Option Nat
  second : Option Nat
  third : Option Nat
  fourth : Option Nat
  deriving DecidableEq

def queue (xs : List Nat) : Queue :=
  ⟨cell xs 0,cell xs 1,cell xs 2,cell xs 3⟩

def Queue.shift (q : Queue) : Queue := ⟨q.second,q.third,q.fourth,none⟩

theorem projected (first : Nat) (tail : List Nat) (small : tail.length < 4) :
    (queue (first :: tail)).first = some first ∧
    (queue (first :: tail)).shift = queue tail := by
  have absent : cell tail 3 = none := by
    cases eq : cell tail 3 with
    | none => rfl
    | some value => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ small) (cell_length eq))
  refine ⟨rfl,?_⟩
  change Queue.mk (cell tail 0) (cell tail 1) (cell tail 2) none = queue tail
  rw [queue,absent]

/-- Every byte read below precedes its corresponding update. The next
iteration uses the post-write buffer. Slots omitted from the projected
queue are null in the four global variables. -/
inductive ByteRun (a : Fixed) (f : Field) (little : Bool) (e : Option Edit) :
    Nat → State → Bytes → State → Bytes → Prop
  | done : ByteRun a f little e 0 s h s h
  | more : s.index < a.count →
      a.get f.format little s.index h = .primitive (datum value) →
      s.expected = expected :: rest → (queue s.expected).first = some expected → datum value = datum expected →
      (queue s.expected).shift = queue rest →
      Action a f little e h next →
      ByteRun a f little e n (s.advance e (.num value) expected rest) next t k →
      ByteRun a f little e (n+1) s h t k

variable {a : Fixed} {f : Field} {little : Bool} {e : Option Edit}
  {n : Nat} {s t : State} {v w : Scalar} {h k : Bytes}

theorem simulate (pre : Prefix (engine e) [] n v s w t)
    (short : s.expected.length ≤ 4) (ok : allowed f a.count e = true)
    (mirror : Mirrors a f little s.table h) :
    ∃ k, ByteRun a f little e n s h t k ∧ Mirrors a f little t.table k := by
  induction pre generalizing h with
  | zero => exact ⟨h,.done,mirror⟩
  | @more s value u out after n v w t pull ran again _ ih =>
    obtain ⟨x,atIndex,scalar,eq⟩ := fetched pull
    subst u
    subst value
    obtain ⟨expected,rest,queueEq,same,nextState⟩ := successful ran again
    subst after
    rw [queueEq,List.length] at short
    have size : rest.length < 4 := short
    have ready := projected expected rest size
    obtain ⟨next,effect,after⟩ := update ok mirror
    obtain ⟨k,steps,valid⟩ := ih (Nat.le_of_lt size) after
    have current := mirror.read _ _ atIndex
    have inside := cell_length atIndex
    rw [mirror.size] at inside
    refine ⟨k,.more inside current queueEq ?_ same ?_ effect steps,valid⟩
    · rw [queueEq]
      exact ready.1
    · rw [queueEq]
      exact ready.2

theorem ByteRun.count (history : ByteRun a f little e n s h t k) :
    t.index = s.index+n ∧ t.observations.length = s.observations.length+n := by
  induction history with
  | done => exact ⟨rfl,rfl⟩
  | more _ _ _ _ _ _ _ _ ih =>
    constructor
    · rw [ih.1,State.advance]
      dsimp only
      rw [Nat.add_assoc,Nat.add_comm 1]
    · rw [ih.2,State.advance]
      dsimp only
      rw [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1]

theorem ByteRun.consumed (history : ByteRun a f little e n s h t k) :
    s.expected.length = t.expected.length+n := by
  induction history with
  | done => rfl
  | more _ _ shape _ _ _ _ _ ih =>
    rw [shape,List.length]
    exact congrArg Nat.succ ih

theorem ByteRun.framed (history : ByteRun a f little e n s h t k)
    {buffer pos} (other : buffer ≠ a.buffer) : k buffer pos = h buffer pos := by
  induction history with
  | done => rfl
  | more _ _ _ _ _ _ effect _ ih =>
    rw [ih]
    cases e with
    | none => exact congrArg (fun bytes : Bytes => bytes buffer pos) (Eq.symm effect)
    | some edit => exact (Writes.exact (i := edit.index) (x := edit.value) effect).2.2 _ _ other

end JsProof.Test262.ForOf.Typed
