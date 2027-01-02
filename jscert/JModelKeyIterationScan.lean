import JModelKeyIterationSetup
import JModelArrayLengthEffects

/-!
Resolve the read-only result key stream once. The body reads the
live heap at each comparison, threads the counter through the scan
and stops at the first successful break without checking the suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyVisit
open Test262 Test262.KeyIteration
open Objects (ObjectId Heap)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
open Values (Text)
variable {h t u : KeyIteration.World} {xs ys : List KeyIteration.Setup} {i j : ObjectId}
  {temp : Option ObjectId} {api : KeyIteration.API} {out : Objects.Enumerate.Trace KeyIteration.Context}
  {p : KeyIteration.Program} {strict : Bool} {src : String}

variable {guarded : Bool} {ks : List Text} {test : KeyIteration.Test}

def scan (j : ObjectId) (temp : Option ObjectId) (guarded : Bool) :
    List Text → KeyIteration.Test → Code KeyIteration.World Unit
  | [],op => insist op.final (.done ())
  | k::ks,op => .read fun h =>
    fetch (advance ⟨h,j,temp,guarded⟩ k op) fun
      | none => .done ()
      | some next => scan j temp guarded ks next

theorem scanned :
    Flow.Runs machine (scan j temp guarded ks test) h () t ↔
    Observed ⟨h,j,temp,guarded⟩ test ks ∧ h = t := by
  induction ks generalizing test with
  | nil =>
    rw [scan,insisting,Flow.Runs.done_iff,and_iff_right rfl]
    exact and_congr ⟨Observed.done,fun ok => by cases ok with | done eq => exact eq⟩ Iff.rfl
  | cons k ks ih =>
    rw [scan,Flow.Runs.read_iff,fetching]
    constructor
    · rintro ⟨next,hit,rest⟩
      cases next with
      | none => exact ⟨.stop hit,(Flow.Runs.done_iff.mp rest).2⟩
      | some op =>
        obtain ⟨seen,rfl⟩ := ih.mp rest
        exact ⟨.next hit seen,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | stop hit => exact ⟨_,hit,.done⟩
      | next hit rest => exact ⟨_,hit,ih.mpr ⟨rest,rfl⟩⟩

theorem break_skips {name : Text} (hit : advance ⟨h,j,temp,guarded⟩ name test = some none)
    (tail : List Text) : Ends (scan j temp guarded (name :: tail) test) h () h :=
  AsyncMachine.relation.mpr (scanned.mpr ⟨.stop hit,rfl⟩)

def Checked (h : KeyIteration.World) (j : ObjectId) (temp : Option ObjectId) :
    KeyIteration.Goal → Prop
  | .loop ownOnly op =>
    ∃ keys, Flow.ForInLoop.Completed (Flow.ForInLoop.compile Objects.ForIn.still) h
      (Objects.ForIn.start j) keys h ∧ Ends (scan j temp ownOnly keys op) h () h
  | .first length value =>
    ArrayLengthVM.Read invoke h j Objects.Assign.lengthKey (.object j) h.nodes.length
      (.normal (.primitive (.number (.ofNat length))),h) ∧
    ArrayLengthVM.Read invoke h j (Objects.Assign.indexKey 0) (.object j) h.nodes.length
      (.normal (text value),h)

theorem checked {g : KeyIteration.Goal} :
    Checked h j temp g ↔ Observations h j temp g := by
  cases g with
  | first => exact and_congr ArrayLengthVM.read_iff ArrayLengthVM.read_iff
  | loop =>
    rw [Checked,Observations]
    exact exists_congr fun _ =>
      and_congr (Flow.ForInLoop.completed_iff (Flow.ForInLoop.models _))
        (AsyncMachine.relation.trans (scanned.trans (and_iff_left rfl)))

end JsProof.JSCert.Registered.KeyVisit
