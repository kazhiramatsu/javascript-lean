import FlowTypedSetResizeStep
import ObjectTypedTransferRun

/-! Unbounded transfer executions are exactly the finite VM traces
for a sufficient number of frame transitions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResizeComposition
open TypedSetResize
open Objects (Heap Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (Operation Frame Action Phase Status)
open IteratorResize (Region owner)
open Flow.Linear (Code effect machine expansion sequence require fetch store)
open DataViewFlow (Trace)
open Values (Datum Number)
open GeneratorMeta (V)
variable {r : Region} {e : Element} {le : Bool} {b t u : Block} {k : Key}
  {i n m j : Nat} {x : Datum} {v : V} {p : Call} {q f : Frame} {act : Action}
  {phase : Phase} {result : Status}
open Objects.TypedArrays.Transfer (stopped)
variable {fuel : Nat}

def tick (p : Call) (e : Element) (le : Bool) (f : Frame) : Code State Frame :=
  .read fun s => perform p e le (issue p e s.block s.requested f)

def drive (p : Call) (e : Element) (le : Bool) :
    Nat → Frame → Code State (Phase × Status)
  | 0,_ => .blocked "transfer frame bound"
  | fuel+1,f =>
    match stopped f with
    | some answer => .done answer
    | none => (tick p e le f).bind (drive p e le fuel)

def Bounded (p : Call) (e : Element) (le : Bool) (fuel : Nat) (b : Block) (n : Nat)
    (f : Frame) (t : Block) (m : Nat) (phase : Phase) (result : Status) :=
  Trace (drive p e le fuel f) ⟨b,n⟩ (phase,result) ⟨t,m⟩

theorem stopped_iff : stopped f = some (phase,result) ↔ f = .stop phase result := by
  cases f <;> constructor <;> intro ok <;> cases ok <;> rfl

theorem active (ok : Performs p e le b n (issue p e b n f) t m q) : stopped f = none := by
  cases stop : stopped f with
  | none => rfl
  | some out =>
    obtain ⟨a,x⟩ := out
    cases stopped_iff.mp stop
    cases ok

theorem next_iff (go : stopped f = none) :
    Bounded p e le (fuel+1) b n f t m phase result ↔
      ∃ q u j, Performs p e le b n (issue p e b n f) u j q ∧
        Bounded p e le fuel u j q t m phase result := by
  rw [Bounded,drive,go]
  dsimp only
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨q,⟨u,j⟩,step,tail⟩
    exact ⟨q,u,j,performs_iff.mp (Flow.VM.execution_iff.mpr
      (Flow.Runs.read_iff.mp step)),Flow.VM.execution_iff.mpr tail⟩
  · rintro ⟨q,u,j,step,tail⟩
    exact ⟨q,⟨u,j⟩,.read (Flow.VM.execution_iff.mp (performs_iff.mpr step)),
      Flow.VM.execution_iff.mp tail⟩

def Executed (p : Call) (e : Element) (le : Bool) (b : Block) (n : Nat)
    (f : Frame) (t : Block) (m : Nat) (phase : Phase) (result : Status) :=
  ∃ fuel, Bounded p e le fuel b n f t m phase result

theorem execution_iff :
    Executed p e le b n f t m phase result ↔ Runs p e le b n f t m phase result := by
  constructor
  · rintro ⟨bound,ok⟩
    induction bound generalizing b n f with
    | zero => cases Flow.VM.execution_iff.mp ok
    | succ fuel ih =>
      cases stop : stopped f with
      | none =>
        obtain ⟨_,_,_,step,tail⟩ := (next_iff stop).mp ok
        exact .next step (ih tail)
      | some out =>
        obtain ⟨a,x⟩ := out
        cases stopped_iff.mp stop
        cases Flow.VM.execution_iff.mp ok
        exact .stop
  · intro ok
    induction ok with
    | stop => exact ⟨1,.refl⟩
    | next step _ ih =>
      obtain ⟨fuel,tail⟩ := ih
      exact ⟨fuel+1,(next_iff (active step)).mpr ⟨_,_,_,step,tail⟩⟩

end JsProof.Test262.TypedSetResizeComposition
