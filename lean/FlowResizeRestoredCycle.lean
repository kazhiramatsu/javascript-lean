import FlowResizeRestoredHelpers

/-! Keep the property tests before and after both resizes. Every
read and write is bound to the corresponding block in the cycle. -/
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
open TypedArrayWrite (Primitive)
open Flow.Series (compile)

structure Presence (e : Element) (le : Bool) (n m k : Nat) (s t u : Block) : Prop where
  sequence : Sequence e n m k (fresh e n m) s t u
  before : HasAll (snap e le n (fresh e n m)) n true
  during : HasAll (snap e le n s) n false
  again : HasAll (snap e le n t) n true
  final : HasAll (snap e le n u) n true

theorem presence_iff : Presence e le n m k s t u ↔ TypedRABRestored.Presence e le n m k s t u :=
  ⟨fun h => ⟨sequence_iff.mp h.sequence,has_all.mp h.before,has_all.mp h.during,
      has_all.mp h.again,has_all.mp h.final⟩,
   fun h => ⟨sequence_iff.mpr h.sequence,has_all.mpr h.before,has_all.mpr h.during,
      has_all.mpr h.again,has_all.mpr h.final⟩⟩

structure Contents (e : Element) (le : Bool) (n m k v : Nat) (b s t u : Block) : Prop where
  helpers : Helpers e
  argument : v ≤ 10
  initial : SeenAll e le n (fun _ => 0) (fresh e n m)
  writes : Stores e le n id (fresh e n m) n b
  before : SeenAll e le n id b
  sequence : Sequence e n m k b s t u
  unavailable : ∀ i, i < n → Observed (snap e le n s) i false .undef
  ignored : ∀ i, i < n → Set e le n i v s s
  again : SeenAll e le n (value k) t
  final : SeenAll e le n (value k) u

theorem contents_iff :
    Contents e le n m k v b s t u ↔ TypedRABRestored.Contents e le n m k v b s t u :=
  ⟨fun h => ⟨helpers_iff.mp h.helpers,h.argument,seen_all.mp h.initial,writes_iff.mp h.writes,
      seen_all.mp h.before,sequence_iff.mp h.sequence,fun j lt => observed_iff.mp (h.unavailable j lt),
      fun j lt => set_iff.mp (h.ignored j lt),seen_all.mp h.again,seen_all.mp h.final⟩,
   fun h => ⟨helpers_iff.mpr h.helpers,h.argument,seen_all.mpr h.initial,writes_iff.mpr h.writes,
      seen_all.mpr h.before,sequence_iff.mpr h.sequence,fun j lt => observed_iff.mpr (h.unavailable j lt),
      fun j lt => set_iff.mpr (h.ignored j lt),seen_all.mpr h.again,seen_all.mpr h.final⟩⟩

theorem sizes (writes : Stores e le n f s i t) : t.size = s.size ∧ t.maximum = s.maximum := by
  induction i generalizing t with
  | zero =>
    rw [Stores] at writes
    exact writes ▸ ⟨rfl,rfl⟩
  | succ _ ih =>
    obtain ⟨b,old,cell⟩ := writes
    exact ⟨cell.1.trans (ih old).1,cell.2.1.trans (ih old).2⟩

def cycle (hook : Primitive S) (h : Heap S) (e : Element) (le : Bool) (n m k v : Nat) :
    Code Block Unit :=
  .read fun b =>
    (Flow.Linear.isolate (state b h) (compile (assign hook e le n id) (List.range n))).bind
      fun out => .write {b with data := out.2.bytes} (interrupted hook h e le n m k v)

theorem cycle_trace (a : Contents e le n m k v b s t u) (hook : Primitive S) (h : Heap S) :
    Trace (cycle hook h e le n m k v) (fresh e n m) () u := by
  have frame : {fresh e n m with data := b.data} = b := by
    obtain ⟨sz,limit⟩ := sizes a.writes
    change (⟨(fresh e n m).size,(fresh e n m).maximum,b.data⟩ : Block) = b
    rw [← sz,← limit]
  refine Flow.VM.execution_iff.mpr (Runs.read_iff.mpr
    (Runs.bind_iff.mpr ⟨((),state b h),fresh e n m,?_,?_⟩))
  · exact Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (stores_trace a.writes hook h),rfl⟩
  · apply Runs.write_iff.mpr
    change Runs machine (interrupted hook h e le n m k v) {fresh e n m with data := b.data} () u
    rw [frame]
    exact Flow.VM.execution_iff.mp (interrupted_trace a.sequence a.ignored hook h)

end JsProof.Test262.ResizeRestored
