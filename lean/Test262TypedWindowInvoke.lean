import Test262TypedWindowMemory

/-!
Successful calls with inherited lookup, observed casts, native species,
optional slice revalidation, byte movement and indexed reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)


def Movement (w : Witness) (cut : Span) (n : Nat) (mem : Bytes) : Method → Prop
  | .slice =>
    (0 < cut.count → w.length = some n ∧ min cut.finish n = cut.finish) ∧
    TypedArrays.Window.Copied w (output w cut .slice) cut mem (post w cut mem .slice)
  | .subarray =>
    (output w cut .subarray).view.buffer = w.view.buffer ∧
    post w cut mem .subarray = mem

structure Observed (a : Input) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (env : Setup) (r : Row) (cut : Span) (t : Memory) : Prop where
  get : TypedSpecies.Inherited (a.sample.request.layout e f) (op r.request.method)
  cast : TypedArrays.Window.Prepared (ops env) (original a e f) r.request initial (.normal cut,t)
  bounds : Bound cut a.cells.length
  species : Constructed (original a e f) cut r.request.method
  transfer : Movement (original a e f) cut a.cells.length (rebase mem) r.request.method
  stable : ∀ i, post (original a e f) cut (rebase mem) r.request.method sourceBuffer i = mem bufferId i
  size : (output (original a e f) cut r.request.method).length = some r.expected.length
  getIndex : TypedRange.Indexed (output (original a e f) cut r.request.method) le
    (post (original a e f) cut (rebase mem) r.request.method) r.expected

def Successful (a : Input) (env : Setup) (e : Element) (f : Factory)
    (le : Bool) (mem : Bytes) (r : Row) :=
  ∃ cut t, Observed a e f le mem env r cut t

def claim (a : Input) (r : Row) : Option (Outcome (List Event) Span) → Bool
  | some (.normal cut,_) => decide (cut.count = r.expected.length) && compare a.cells cut.first r.expected
  | _ => false

def Row.check (a : Input) (env : Setup) (r : Row) :=
  claim a r (evaluate env a.cells.length false r.request) &&
  claim a r (evaluate env a.cells.length true r.request)

variable {a : Input} {env : Setup} {e : Element} {f : Factory} {cut : Span}
  {mem : Bytes} {le : Bool} {r : Row}

theorem moved (ready : TypedArrayIndex.Prepared a.sample e f le mem)
    (ok : Bound cut a.cells.length) (m : Method) :
    Movement (original a e f) cut a.cells.length (rebase mem) m := by
  cases m with
  | slice =>
    exact ⟨fun _ => ⟨TypedSpecies.length ready,Nat.min_eq_left ok.finish⟩,copied _ _ _ _ _⟩
  | subarray => exact ⟨rfl,rfl⟩

theorem successful (ready : TypedArrayIndex.Prepared a.sample e f le mem)
    (limit : a.cells.length ≤ 10) (ok : Row.check a env r = true) :
    Successful a env e f le mem r := by
  obtain ⟨fixed,tracking⟩ := Bool.and_eq_true_iff.mp ok
  have accepted : claim a r (evaluate env a.cells.length (tracks f) r.request) = true := by
    cases tracks f
    · exact fixed
    · exact tracking
  cases ran : evaluate env a.cells.length (tracks f) r.request with
  | none => rw [ran] at accepted;cases accepted
  | some result =>
    rw [ran] at accepted
    obtain ⟨completion,t⟩ := result
    cases completion with
    | normal cut =>
      obtain ⟨size,vals⟩ := Bool.and_eq_true_iff.mp accepted
      have same := of_decide_eq_true size
      have cast := (evaluated ready).mp ran
      have bounds := TypedArrays.Window.bounded (TypedSpecies.length ready) cast
      have made := constructed bounds e f r.request.method
      have length := made.length.trans (congrArg some same)
      have small : r.expected.length ≤ 10 := by
        rw [← same]
        exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) bounds.total) limit
      exact ⟨cut,t,TypedSpecies.lookup _ _,cast,bounds,made,moved ready bounds _,
        stable _ _ _ _ _ _,length,TypedRange.indexed length small (contents ready same vals)⟩
    | _ => cases accepted
end JsProof.Test262.TypedWindow
