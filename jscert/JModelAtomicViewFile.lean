import JModelAtomicViewMemory
import JModelPipeline

/-!
Every accepted program has a concrete execution on the supplied bytes,
with a unique terminal buffer. Success also certifies the source count
and cache checks. This does not require initially zero storage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicViewFile
open Test262 Test262.AtomicViews AtomicViewMemory
open Objects.DataViews (Bytes Span)
open Flow.Linear (machine)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicViews.Program} {n : Nat}
    {little : Bool} {h t : Bytes}

def Memory (p : AtomicViews.Program) (little : Bool) (h t : Bytes) :=
  Flow.Runs machine (sequence p.code little (kinds p.big)) h () t

def Evidence (p : AtomicViews.Program) (n : Nat) :=
  (∀ e ∈ kinds p.big, Lane p e) ∧ n = p.probes ∧
    ∀ little h, ∃ t, Memory p little h t

theorem evidence_iff : Evidence p n ↔ AtomicViews.Runs strict p n := by
  constructor
  · rintro ⟨all,count,_⟩
    exact ⟨fun _ mem => lane_iff.mp (all _ mem),count⟩
  · intro ok
    refine ⟨fun _ m => lane_iff.mpr (ok.ready _ m),ok.count,?_⟩
    intro order bytes
    obtain ⟨out,ran⟩ := ok.sequence order bytes
    exact ⟨out,sequence_iff.mpr ran⟩

theorem unique {u : Bytes} (a : Memory p little h t) (b : Memory p little h u) :
    t = u :=
  (sequence_iff.mp a).unique (sequence_iff.mp b)

theorem preserves {slot : Span} (ran : Memory p little h t)
    (outside : ∀ e ∈ kinds p.big, (comparison e little).Apart slot ∧
      ∀ i, i < 20 → (span e little i).Apart slot) :
    slot.read t = slot.read h :=
  (sequence_iff.mp ran).preserves outside

theorem location (ok : Evidence p n) {e} (selected : e ∈ kinds p.big) (g : Generator) :
    ∃ x, g.raw = some x ∧ AtomicAccess.numberIndex x = .ok g.index ∧
      ∀ op ∈ [AtomicCell.Step.write true p.boundary.stored,p.boundary.op],
        AtomicAccess.access op.operation ⟨some (layout e true),true⟩ (indexOf x) () =
          (.ok ⟨layout e true,g.index,g.index*e.bytes+32⟩,()) :=
  (lane_iff.mp (ok.1 e selected)).indices g

theorem file : AtomicViews.Pass strict src ↔
    Accepted sys s AtomicViews.lex AtomicViews.parse strict src (fun p => ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,done⟩ => ⟨ts,b,h,r,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,k,done⟩ => ⟨ts,b,k,h,r,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicViewFile
