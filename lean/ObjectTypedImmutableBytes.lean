import ObjectTypedImmutable
import ObjectTypedTransferClone

/-!
TC39 Immutable ArrayBuffers proposal, §§25.1.3.3 and 25.1.6.9.
The source is a live unshared fixed-length mutable buffer without
a detach key. The destination is a new object. Allocation succeeds.
Calling transferToImmutable with no arguments copies the whole block,
detaches the source and protects the destination. Both full-length
views have the same element type. No endian choice is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Immutable
open DataViews (Bytes)
open Transfer (Copied copied rawCopy)

def collect (data : Nat → UInt8) : Nat → Nat → List UInt8
  | 0,_ => []
  | n+1,i => data i :: collect data n (i+1)

theorem collect_eq {a b : Nat → UInt8} {n offset : Nat}
    (same : ∀ i, i < n → a (offset+i) = b (offset+i)) :
    collect a n offset = collect b n offset := by
  induction n generalizing offset with
  | zero => rfl
  | succ n ih =>
    rw [collect,collect,show a offset = b offset from same 0 (Nat.zero_lt_succ _)]
    apply congrArg (List.cons _)
    apply ih
    intro i lt
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact same _ (Nat.succ_lt_succ lt)

structure World where
  bytes : Bytes
  load : Observe
  locked : Protection

structure Fresh (w : World) (a b : Witness) (n : Nat) : Prop where
  live : w.load a.view.buffer = .live (n*a.view.element.bytes)
  usable : w.locked a.view.buffer = false
  apart : a.view.buffer ≠ b.view.buffer
  same : a.view.element = b.view.element
  original : a.length = some n
  full : b.length = some n
  first : a.view.offset = 0
  next : b.view.offset = 0
  sourceCapacity : a.capacity = w.load a.view.buffer
  targetCapacity : b.capacity = .live (n*b.view.element.bytes)
  fixed : b.view.fixed = some n

def transfer (w : World) (a b : Witness) : World :=
  ⟨rawCopy a b 0 w.bytes,
    fun i => if i = a.view.buffer then .detached
             else if i = b.view.buffer then .live a.byteLength else w.load i,
    fun i => if i = b.view.buffer then true else w.locked i⟩

def block (w : World) (id : ObjectId) (size : Nat) : ImmutableBuffer.Block :=
  ⟨collect (w.bytes id) size 0,w.locked id⟩

structure Transferred (w t : World) (a b : Witness) (n : Nat) : Prop where
  start : Fresh w a b n
  ran : t = transfer w a b
  copied : Copied a b 0 n n w.bytes t.bytes
  sourceGone : t.load a.view.buffer = .detached
  extent : t.load b.view.buffer = b.capacity
  immutable : t.locked b.view.buffer = true
  others : ∀ id, id ≠ a.view.buffer → id ≠ b.view.buffer →
    t.load id = w.load id ∧ t.locked id = w.locked id ∧ ∀ i, t.bytes id i = w.bytes id i

variable {w t : World} {a b : Witness} {n i : Nat}

theorem transferred (ok : Fresh w a b n) : Transferred w (transfer w a b) a b n := by
  have done := copied ok.same ok.original ok.full (start:=0)
    (by rw [Nat.zero_add];exact Nat.le_refl _) w.bytes
  refine ⟨ok,rfl,done,?_,?_,?_,?_⟩
  · simp only [transfer,ite_true]
  · simp only [transfer,ite_eq_right (Ne.symm ok.apart),ite_true]
    rw [ok.targetCapacity,Witness.byteLength,ok.original,ok.same];rfl
  · simp only [transfer,ite_true]
  · intro id x y
    refine ⟨?_,?_,fun _ => done.transfer.outside (.inl y)⟩ <;>
      simp only [transfer,ite_eq_right x,ite_eq_right y]

theorem Transferred.byte (run : Transferred w t a b n) (inside : i < a.byteLength) :
    t.bytes b.view.buffer i = w.bytes a.view.buffer i := by
  have h := run.copied.byte inside
  change t.bytes b.view.buffer (b.view.offset+0*b.view.element.bytes+i) = _ at h
  rw [run.start.next,run.start.first,Nat.zero_mul,Nat.zero_add] at h
  exact h

theorem Transferred.fixed (run : Transferred w t a b n) :
    let old := block w a.view.buffer a.byteLength
    let kept := block t b.view.buffer a.byteLength
    kept.data = old.data ∧ ∀ r, ImmutableBuffer.operate kept r = .typeError kept := by
  refine ⟨collect_eq (fun i h => ?_),ImmutableBuffer.rejected_iff.mpr run.immutable⟩
  rw [Nat.zero_add]
  exact run.byte h

theorem Transferred.lane (run : Transferred w t a b n) (le : Bool) (inside : i < n) :
    (Transfer.lane b.view le i).read t.bytes = (Transfer.lane a.view le i).read w.bytes := by
  have same := run.copied.lane le inside
  rw [Nat.zero_add] at same
  exact same

end JsProof.Objects.TypedArrays.Immutable
