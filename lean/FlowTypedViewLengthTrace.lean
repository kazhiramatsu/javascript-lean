import FlowTypedViewLengthAttempt

/-! A single instruction stream transports the backing block, local
binding and unused resource decisions. Splitting is valid at any
instruction boundary and preserves the unused suffix exactly. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
open Flow.Series (compile)
open Objects.DataViews (toIndex)
variable {u w : State} {op : Step}

def step (l : Layout) (tight : Bool) (call : Objects.Calls Unit) :
    Step → Code State Unit
  | .declare seed => .read fun w => .write (w.1,assign l none seed,w.2.2) (.done ())
  | .expect field val => observe l tight call field val
  | .attempt req yes no => attempt l tight req yes no

def Run (l : Layout) (tight : Bool) (call : Objects.Calls Unit)
    (ss : List Step) (w u : State) :=
  Trace (compile (step l tight call) ss) w () u

theorem append : Run l tight call (ss ++ tail) w u ↔
    ∃ mid, Run l tight call ss w mid ∧ Run l tight call tail mid u :=
  Flow.Series.trace_append

theorem empty : Run l tight call [] w u ↔ w = u := by
  rw [Run,Trace,Flow.VM.execution_iff,compile,Runs.done_iff]
  exact ⟨And.right,fun same => ⟨rfl,same⟩⟩

theorem cons : Run l tight call (op::ss) w u ↔
    ∃ mid, Trace (step l tight call op) w () mid ∧ Run l tight call ss mid u := by
  rw [Run,Trace,Flow.VM.execution_iff,Flow.Series.cons]
  exact exists_congr fun _ => and_congr Flow.VM.execution_iff.symm Flow.VM.execution_iff.symm

theorem declare : Run l tight call (.declare a::ss) (b,x,bits) u ↔
    Run l tight call ss (b,assign l none a,bits) u := by
  rw [cons]
  constructor
  · rintro ⟨_,did,rest⟩
    cases Runs.write_iff.mp (Runs.read_iff.mp (Flow.VM.execution_iff.mp did))
    exact rest
  · exact fun rest => ⟨_,Flow.VM.execution_iff.mpr (.read (.write .done)),rest⟩

theorem expect : Run l tight call (.expect f a::ss) (b,x,bits) u ↔
    (∃ amount, assign l x a = some amount ∧ (tight = true → amount = f.read l b.size) ∧
      GetNumber l b.size f amount) ∧ Run l tight call ss (b,x,bits) u := by
  rw [cons]
  constructor
  · rintro ⟨_,did,rest⟩
    obtain ⟨ok,rfl⟩ := observed.mp did
    exact ⟨ok,rest⟩
  · exact fun ⟨ok,rest⟩ => ⟨_,observed.mpr ⟨ok,rfl⟩,rest⟩

theorem resize : Run l tight call (.attempt req y z::ss) (b,x,allow::rest) u ↔
    ∃ n t, toIndex (req.numeric l.kind) = .ok n ∧
      (tight = true → req.valid = true ∧ n ≤ b.maximum) ∧
      Resize bufferId b n allow (allow,t) ∧
      Run l tight call ss (t,assign l x (if allow then y else z),rest) u := by
  rw [cons]
  constructor
  · rintro ⟨_,did,rest⟩
    obtain ⟨n,t,idx,ok,changed,rfl⟩ := attempt_iff.mp did
    exact ⟨n,t,idx,ok,changed,rest⟩
  · exact fun ⟨n,t,idx,ok,changed,rest⟩ => ⟨_,
      attempt_iff.mpr ⟨n,t,idx,ok,changed,rfl⟩,rest⟩

end JsProof.Test262.TypedViewLengthComposition
