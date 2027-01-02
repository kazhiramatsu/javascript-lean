import JModelAtomicRetryPool

/-!
Recompute the reply at the actual word read from memory. Only after
the previous value, transfer result and assertion agree is this record
committed. The primitive also serves the interleaved counter proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryMemory
open Test262 Test262.AtomicCell
open Objects.DataViews (Bytes Span Format)
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
variable {h t : Bytes} {f : Format} {a : Span} {r : AtomicCell.Record}
    {rs : List AtomicCell.Record}

def record (f : Format) (a : Span) (r : AtomicCell.Record) : Code Bytes Unit :=
  .read fun h =>
    insist (decide (a.read h = r.prior)) <|
      fetch (transfer f (a.read h) r.call.step) fun reply =>
        insist (decide (reply = r.reply)) <|
          insist (r.call.check.holds f reply) <|
            .write (r.commit a h) (.done ())

theorem record_iff : Flow.Runs machine (record f a r) h () t ↔
    a.read h = r.prior ∧ r.Checked f ∧ r.commit a h = t := by
  rw [record,Flow.Runs.read_iff,guard_iff,decide_eq_true_eq,fetch_iff]
  constructor
  · rintro ⟨before,reply,call,rest⟩
    obtain ⟨same,tail⟩ := guard_iff.mp rest
    have eq := of_decide_eq_true same
    subst reply
    rw [before] at call
    obtain ⟨holds,write⟩ := guard_iff.mp tail
    exact ⟨before,⟨transfer_iff.mp call,holds⟩,
      (Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp write)).2⟩
  · rintro ⟨before,⟨ran,ok⟩,rfl⟩
    rw [before]
    exact ⟨rfl,_,transfer_iff.mpr ran,
      guard_iff.mpr ⟨decide_eq_true rfl,guard_iff.mpr ⟨ok,.write .done⟩⟩⟩

theorem serial_iff : Flow.Runs machine (Flow.Series.compile (record f a) rs) h () t ↔
    Serial f a rs h t := by
  induction rs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .nil,fun ok => by cases ok; rfl⟩
  | cons r rs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,one,tail⟩
      obtain ⟨before,checked,rfl⟩ := record_iff.mp one
      exact .cons before checked (ih.mp tail)
    · intro ok
      cases ok with
      | cons before checked tail =>
        exact ⟨_,record_iff.mpr ⟨before,checked,rfl⟩,ih.mpr tail⟩

end JsProof.JSCert.Registered.AtomicRetryMemory
