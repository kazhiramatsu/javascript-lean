import FlowResizeRestoredStores
import FlowTypedResizeBlock

/-! Shrink, restore the original capacity, then expand to the
allocation limit. Each operation receives the whole preceding block,
so the retained prefix and the cleared suffix can be identified. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRestored
open TypedRABRestored (snap layout state fresh opening value)
open Objects (Heap)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open ForOf.Resize (scalar)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {S : Type} {e : Element} {le live : Bool} {a : Snapshot} {x : Objects.Value}
  {n m k i v : Nat} {b s t u : Block} {f : Nat → Nat} {p : TypedRABRestored.Program}
open TypedResizeComposition (adjust adjust_iff)
open ForOf.Resize (load)
open TypedArrayWrite (Primitive)
open Flow.Series (compile)

structure Sequence (e : Element) (n m k : Nat) (b s t u : Block) : Prop where
  cut : Trace (adjust 0 (k*e.bytes) true) b true s
  grow : Trace (adjust 0 (n*e.bytes) true) s true t
  expand : Trace (adjust 0 (m*e.bytes) true) t true u

theorem sequence_iff : Sequence e n m k b s t u ↔ TypedRABRestored.Sequence e n m k b s t u :=
  ⟨fun h => ⟨adjust_iff.mp h.cut,adjust_iff.mp h.grow,adjust_iff.mp h.expand⟩,
   fun h => ⟨adjust_iff.mpr h.cut,adjust_iff.mpr h.grow,adjust_iff.mpr h.expand⟩⟩

theorem preserved (h : Sequence e n m k b s t u) (size : b.size = n*e.bytes)
    (prior : load e le i b = .primitive (scalar e i)) (room : n ≤ m) (valid : i < n) :
    load e le i t = .primitive (scalar e (if i < k then i else 0)) ∧
    load e le i u = load e le i t :=
  ⟨(sequence_iff.mp h).restore size prior valid,(sequence_iff.mp h).keep room valid⟩

def resize (e : Element) (n : Nat) : Code Block Unit :=
  (adjust 0 (n*e.bytes) true).bind fun ok => require (ok = true) (.done ())

theorem resized (ran : Trace (adjust 0 (n*e.bytes) true) b true t) :
    Runs machine (resize e n) b () t :=
  Runs.bind_iff.mpr ⟨true,t,Flow.VM.execution_iff.mp ran,
    require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem sequence_trace (path : Sequence e n m k b s t u) :
    Trace (compile (resize e) [k,n,m]) b () u :=
  Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr ⟨s,resized path.cut,
    Flow.Series.cons.mpr ⟨t,resized path.grow,
      Flow.Series.cons.mpr ⟨u,resized path.expand,Flow.Series.empty.mpr rfl⟩⟩⟩)

def interrupted (hook : Primitive S) (h : Heap S) (e : Element) (le : Bool)
    (n m k v : Nat) : Code Block Unit :=
  (resize e k).bind fun _ => .read fun s =>
    (Flow.Linear.isolate (state s h) (compile (assign hook e le n (fun _ => v)) (List.range n))).bind
      fun returned => .write {s with data := returned.2.bytes} (compile (resize e) [n,m])

theorem interrupted_trace (path : Sequence e n m k b s t u)
    (writes : ∀ i, i < n → Set e le n i v s s) (hook : Primitive S) (h : Heap S) :
    Trace (interrupted hook h e le n m k v) b () u := by
  refine Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨(),s,resized path.cut,?_⟩)
  refine Runs.read_iff.mpr (Runs.bind_iff.mpr ⟨((),state s h),s,?_,?_⟩)
  · exact Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (stores_trace (ignored writes) hook h),rfl⟩
  · exact Runs.write_iff.mpr (Flow.Series.cons.mpr ⟨t,resized path.grow,
      Flow.Series.cons.mpr ⟨u,resized path.expand,Flow.Series.empty.mpr rfl⟩⟩)

end JsProof.Test262.ResizeRestored
