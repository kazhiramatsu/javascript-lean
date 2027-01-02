import FlowResizeRestoredCells
import FlowSeries

/-! Both assignment loops use the identical indexed operation.
The initial loop changes memory. The second one succeeds at each
index but returns to the exact incoming state of the shrunken view. -/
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
open TypedWriteComposition (indexed)
open TypedArrayWrite (Primitive)
open Flow.Series (compile)

def Stores (e : Element) (le : Bool) (n : Nat) (f : Nat → Nat) (b : Block) : Nat → Block → Prop
  | 0,t => b = t
  | i+1,t => ∃ u, Stores e le n f b i u ∧ Set e le n i (f i) u t

theorem writes_iff : Stores e le n id b k t ↔ TypedRABRestored.Writes e le n b k t := by
  constructor
  · induction k generalizing t with
    | zero =>
      intro eq
      rw [Stores] at eq
      exact eq ▸ .nil
    | succ _ ih =>
      rintro ⟨u,before,cell⟩
      exact .step (ih before) (set_iff.mp cell)
  · intro h
    induction h with
    | nil => rfl
    | step _ cell ih => exact ⟨_,ih,set_iff.mpr cell⟩

theorem ignored (none : ∀ i, i < k → Set e le n i v s s) :
    Stores e le n (fun _ => v) s k s := by
  induction k with
  | zero => rfl
  | succ j ih =>
    exact ⟨s,ih (fun i ok => none i (Nat.lt_succ_of_lt ok)),none j (Nat.lt_succ_self _)⟩

def assign (hook : Primitive S) (e : Element) (le : Bool) (n : Nat) (f : Nat → Nat) (i : Nat) :
    Code (TypedArrayWrite.State S) Unit :=
  (indexed hook (layout e le n) (indexKey i) (.primitive (scalar e (f i)))).bind fun result =>
    require (result = .normal true) (.done ())

theorem store_run (cell : Set e le n i (f i) b t) (hook : Primitive S) (h : Heap S) :
    Runs machine (assign hook e le n f i) (state b h) () (state t h) :=
  Runs.bind_iff.mpr ⟨.normal true,state t h,Flow.VM.execution_iff.mp (cell.2.2 hook h),
    require_iff.mpr ⟨rfl,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem stores_trace (all : Stores e le n f b k t) (hook : Primitive S) (h : Heap S) :
    Trace (compile (assign hook e le n f) (List.range k)) (state b h) () (state t h) := by
  apply Flow.VM.execution_iff.mpr
  induction k generalizing t with
  | zero =>
    rw [Stores] at all
    exact Flow.Series.empty.mpr (congrArg (state · h) all)
  | succ i ih =>
    obtain ⟨u,before,cell⟩ := all
    rw [List.range_succ]
    exact Flow.Series.append.mpr ⟨state u h,ih before,Flow.Series.cons.mpr
      ⟨state t h,store_run cell hook h,Flow.Series.empty.mpr rfl⟩⟩

end JsProof.Test262.ResizeRestored
