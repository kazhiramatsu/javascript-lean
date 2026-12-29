import Test262AtomicFifoDriver

/-!
A complete finite observation allows admission, registration and termination to have different times. Late agents can park after a parent exception and remain pending. Success characterizes precisely equal entry order and an empty terminal queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

open AtomicRetry (fresh)

structure Transcript (k : Kind) (starts : List Nat) (ops : List Input) (ans : Attempts)
    (after : List Nat) (verdict : Verdict) : Prop where
  admission : ValidOrder k starts
  registered : (arrivals ops).Perm agents
  selected : Moves ops [] ans after
  parent : evaluate k starts ans = some verdict

structure Realized (k : Kind) (starts : List Nat) (ops : List Input) (ans : Attempts)
    (after : List Nat) (verdict : Verdict) (s : State S) : Prop where
  partition : arrivals ops = woke ans ++ after
  concrete : ∃ t, Linked 0 ops s ans t after
  ready : ∀ endian, Physical k endian starts (arrivals ops)
  digits : ∀ i ∈ starts ++ woke ans, NumberText.render (.ofNat i) = some (digit i)
  text : ∀ i ∈ woke ans, ∃ r, AtomicRetry.block (i+1) .infinity k.layout 0
      (inspected k.layout 0).reply.result = some r ∧
      AtomicRetry.resume r (called i) = some (ascii "ok") ∧
      ∀ e t, AtomicRetry.resume r e = some t → e = called i ∧ t = ascii "ok"
  firstWrites : ∀ obj,
    AtomicBatch.Pushed obj 0 (starts.map digit) (AtomicBatch.writes obj 0 (starts.map digit))
  secondWrites : k = .spin → ∀ obj,
    AtomicBatch.Pushed obj 0 ((woke ans).map digit)
      (AtomicBatch.writes obj 0 ((woke ans).map digit))
  success : verdict = .success ↔ arrivals ops = starts ∧ after = []

variable {k : Kind} {v : Verdict}

theorem Transcript.size (ok : Transcript k starts ops ans after v) :
    (woke ans).length + after.length = starts.length := by
  rw [← List.length_append,← ok.selected.empty,ok.registered.length_eq,ok.admission.1.length_eq]

theorem Transcript.success (ok : Transcript k starts ops ans after v) :
    v = .success ↔ arrivals ops = starts ∧ after = [] := by
  rw [completed ok.parent,ok.selected.empty]
  constructor
  · intro same
    have len := ok.size
    rw [same] at len
    have nil := List.length_eq_zero_iff.mp (Nat.add_left_cancel
      (show starts.length + after.length = starts.length + 0 from len))
    exact ⟨by rw [nil,List.append_nil,same],nil⟩
  · rintro ⟨order,rfl⟩
    rwa [List.append_nil] at order

theorem Transcript.realized {s : State S} (ok : Transcript k starts ops ans after v)
    (empty : s.waiting 0 = []) :
    Realized k starts ops ans after v s := by
  refine ⟨ok.selected.empty,ok.selected.linked empty,fun e => physical ok.admission e _,
    ?_,fun i _ => (returns k i).2.2,?_,?_ ,ok.success⟩
  · intro i inside
    apply digit_input
    rcases List.mem_append.mp inside with first|second
    · exact ok.admission.1.mem_iff.mp first
    · apply ok.registered.mem_iff.mp
      rw [ok.selected.empty]
      exact List.mem_append.mpr (.inl second)
  · intro obj
    exact dense (by rw [ok.admission.1.length_eq]; decide) _
  · intro _ obj
    apply dense
    exact Nat.le_trans (Nat.le_add_right _ after.length)
      (by rw [ok.size,ok.admission.1.length_eq]; decide)

theorem Transcript.concrete (ok : Transcript k starts ops ans after v) :
    Realized k starts ops ans after v fresh := ok.realized rfl

theorem Transcript.unique (ok : Transcript k starts ops ans after v)
    (alt : Transcript k starts ops more rest u) : ans = more ∧ after = rest ∧ v = u := by
  obtain ⟨rfl,rfl⟩ := ok.selected.deterministic alt.selected
  exact ⟨rfl,rfl,Option.some.inj (ok.parent.symm.trans alt.parent)⟩

end JsProof.Test262.AtomicFifo
