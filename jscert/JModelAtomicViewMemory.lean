import JModelAtomicViewBoundary
import JModelAsyncWaitBytes

/-!
Replay a checked lane against concrete bytes in either byte order.
The front and the boundary loop share the same intermediate buffer,
whose tracked entries agree with the cache reached by the front.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicViewMemory
open Test262 Test262.AtomicViews
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code machine)
open AsyncWaitBytes (execute_iff)
variable {e : Element} {p : AtomicViews.Program} {h k : Bytes} {little : Bool}
    {ops : List Instruction} {es : List Element}

def Lane (p : AtomicViews.Program) (e : Element) : Prop :=
  AtomicCell.lane e = true ∧ (format e).big = p.big ∧
  (∃ cache, Flow.Runs machine (Flow.Series.compile (AtomicViewCache.step e) p.front)
    {} () cache) ∧
  ∃ r, Flow.Runs machine (AtomicViewBoundary.probe p.boundary e) () r ()

theorem lane_iff : Lane p e ↔ Ready p e := by
  constructor
  · rintro ⟨int,fam,⟨cache,ran⟩,r,checked⟩
    exact ⟨int,fam,⟨cache,AtomicViewCache.program_iff.mp ran⟩,
      ⟨r,AtomicViewBoundary.probe_iff.mp checked⟩⟩
  · rintro ⟨int,fam,⟨cache,ran⟩,r,checked⟩
    exact ⟨int,fam,⟨cache,AtomicViewCache.program_iff.mpr ran⟩,
      ⟨r,AtomicViewBoundary.probe_iff.mpr checked⟩⟩

theorem intermediate (ok : Lane p e) (little : Bool) (h : Bytes) :
    ∃ cache mid final,
      Flow.Runs machine (Flow.Series.compile (AtomicViewCache.step e) p.front) {} () cache ∧
      Flow.Runs machine (AsyncWaitBytes.execute e little p.front) h () mid ∧
      Realizes e little mid cache ∧
      Flow.Runs machine (AsyncWaitBytes.execute e little (p.boundary.body generators))
        mid () final ∧
      Flow.Runs machine (AsyncWaitBytes.execute e little p.code) h () final := by
  obtain ⟨integer,_,⟨cache,head⟩,_,checked⟩ := ok
  obtain ⟨mid,first,tracked⟩ := (AtomicViewCache.program_iff.mp head).realize
    integer (fresh e little h)
  obtain ⟨last,tail⟩ := (AtomicViewBoundary.checked checked).loop little generators mid
  exact ⟨cache,mid,last,head,AsyncWaitBytes.execute_iff.mpr first,tracked,
    AsyncWaitBytes.execute_iff.mpr tail,AsyncWaitBytes.execute_iff.mpr (first.append tail)⟩

def sequence (ops : List Instruction) (little : Bool) (es : List Element) :
    Code Bytes Unit :=
  Flow.Series.compile (fun e => AsyncWaitBytes.execute e little ops) es

theorem sequence_iff : Flow.Runs machine (sequence ops little es) h () k ↔
    Visits ops little es h k := by
  unfold sequence
  induction es generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun a => a ▸ .nil,fun a => by cases a; rfl⟩
  | cons a rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      exact .cons (AsyncWaitBytes.execute_iff.mp one) (ih.mp more)
    · intro v
      cases v with
      | cons first tail => exact ⟨_,AsyncWaitBytes.execute_iff.mpr first,ih.mpr tail⟩

end JsProof.JSCert.Registered.AtomicViewMemory
