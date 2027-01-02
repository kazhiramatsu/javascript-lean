import JModelAtomicWordFile

/-!
The very same VM trace is realized in memory at any selected factory
and byte order with zero under the operand span. Other bytes may already
contain data. The isolation condition excludes interference by agents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicWordMemory
open Test262 Test262.AtomicCell AtomicWordFile
open TypedArrayResize (format)
open Objects.DataViews (Bytes zeros)
variable {p : AtomicCell.Program} {e : Objects.TypedArrays.Element}
    {log : Log} {n : Nat} {maker : TypedArrayFamily.Factory} {little : Bool} {h : Bytes}

theorem realized (source : Evidence p n) (chosen : e ∈ p.source.lanes)
    (factory : maker ∈ p.source.factories) (trial : Trial p e log)
    (zero : (span e little).read h = 0) : Witnessed p e maker little h log := by
  obtain ⟨other,proof⟩ := ((evidence_iff (strict := false)).mp source).memory
    chosen factory little zero
  have same := proof.replay
  rw [zero] at same
  cases (trial_iff.mp trial).unique same
  exact proof

theorem memory (source : Evidence p n) (chosen : e ∈ p.source.lanes) :
    ∃ l, Trial p e l ∧
      ∀ f ∈ p.source.factories, ∀ order h, (span e order).read h = 0 →
        Witnessed p e f order h l ∧
        (events p.source.sharedStorage (format e) (span e order) l.records).length =
          (if p.source.sharedStorage then p.code.length else 0) ∧
        (∀ r ∈ l.records, r.Checked (format e) ∧
          r.call.check.Observed ((format e).box r.reply.result)) ∧
        (∀ b, (span e order).Apart b →
          b.read (commit (span e order) l.records h) = b.read h) := by
  obtain ⟨_,l,trial⟩ := source.2.1 e chosen
  refine ⟨l,trial,?_⟩
  intro f selected order bytes empty
  have ok := realized source chosen selected trial empty
  exact ⟨ok,ok.event_count,fun _ mem => ok.observed mem,fun _ apart => ok.framed apart⟩

theorem zeroed (source : Evidence p n) (chosen : e ∈ p.source.lanes)
    (factory : maker ∈ p.source.factories) (trial : Trial p e log) (order : Bool) :
    Witnessed p e maker order zeros log :=
  realized source chosen factory trial (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)

end JsProof.JSCert.Registered.AtomicWordMemory
