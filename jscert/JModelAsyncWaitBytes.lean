import JModelAsyncWaitCell
import Test262AtomicViewsRealize
import FlowSeries

/-!
The full backing store is carried between instructions. A control
assertion reads the comparison span from the post-write bytes. There
is no cache approximation and no appeal to successful source checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitBytes
open Test262 Test262.AtomicViews
open AtomicCell (transfer transfer_iff)
open TypedArrayResize (format)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Element)
open Flow.Linear (machine Code insist fetch)
open AsyncWaitInput (guard_iff fetch_iff)
variable {e : Element} {little : Bool} {h k : Bytes} {i : Instruction}
  {ops : List Instruction} {claim : Expect} {n : Int}

def test (e : Element) (little : Bool) (h : Bytes) (n : Int) : Expect → Bool
  | .discard => true
  | .literal x _ => decide ((format e).box n = x.value)
  | .control _ => decide ((format e).box n =
      (format e).decode ((comparison e little).read h))

theorem test_iff : test e little h n claim = true ↔ claim.Observed e little h n := by
  cases claim with
  | discard => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | _ => exact decide_eq_true_iff

def access (e : Element) (little : Bool) : Instruction → Code Bytes Unit
  | .sample x =>
    .read fun h =>
      let slot := comparison e little
      fetch (transfer (format e) (slot.read h) (.write false x)) fun r =>
        .write ((memory h slot (.write false x) r).commit slot h) (.done ())
  | .shared i step claim =>
    insist (decide (i < 20)) <| .read fun h =>
      let slot := span e little i
      fetch (transfer (format e) (slot.read h) step) fun r =>
        .write ((memory h slot step r).commit slot h) <|
          .read fun k => insist (test e little k r.result claim) (.done ())

theorem access_iff :
    Flow.Runs machine (access e little i) h () k ↔ Accessed e little h i k := by
  constructor
  · intro ok
    cases i with
    | sample =>
      obtain ⟨_,op,write⟩ := fetch_iff.mp (Flow.Runs.read_iff.mp ok)
      cases (Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp write)).2
      exact .sample (transfer_iff.mp op)
    | shared =>
      obtain ⟨bound,read⟩ := guard_iff.mp ok
      obtain ⟨_,op,write⟩ := fetch_iff.mp (Flow.Runs.read_iff.mp read)
      obtain ⟨seen,done⟩ := guard_iff.mp (Flow.Runs.read_iff.mp (Flow.Runs.write_iff.mp write))
      cases (Flow.Runs.done_iff.mp done).2
      exact .shared (of_decide_eq_true bound) (transfer_iff.mp op) (test_iff.mp seen)
  · intro ok
    cases ok with
    | sample op => exact .read (fetch_iff.mpr ⟨_,transfer_iff.mpr op,.write .done⟩)
    | shared bound op seen =>
      exact guard_iff.mpr ⟨decide_eq_true bound,.read (fetch_iff.mpr ⟨_,transfer_iff.mpr op,
        .write (.read (guard_iff.mpr ⟨test_iff.mpr seen,.done⟩))⟩)⟩

def execute (e : Element) (little : Bool) (ops : List Instruction) : Code Bytes Unit :=
  Flow.Series.compile (access e little) ops

theorem execute_iff :
    Flow.Runs machine (execute e little ops) h () k ↔ AtomicViews.History e little h ops k := by
  induction ops generalizing h with
  | nil =>
    rw [execute,Flow.Series.empty]
    exact ⟨fun eq => (by cases eq; exact .nil),fun ok => by cases ok; rfl⟩
  | cons i ops ih =>
    rw [execute,Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      exact .cons (access_iff.mp one) (ih.mp more)
    · intro ok
      cases ok with
      | cons one more => exact ⟨_,access_iff.mpr one,ih.mpr more⟩

end JsProof.JSCert.Registered.AsyncWaitBytes
