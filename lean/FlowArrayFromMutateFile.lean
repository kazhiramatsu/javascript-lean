import FlowArrayFromMutateDispatch
import FlowArrayFromMutateObserve

/-! Keep the actual final heap, status and copy phase. The replay
uses exactly the supplied frame budget and post-copy checks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorMutateComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate store)
open Flow (Runs)
open Objects (ObjectId Key)
open Values (Datum Number)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells (Memory Elements)
open IteratorCells.Id (source control global mapFn)
open IteratorMutate
open GeneratorMeta (V key flag)
open Compound.ArithmeticNumber (sum product quotient)
variable {p : IteratorMutate.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum}


def execute (p : IteratorMutate.Program) : Code Unit IteratorCells.End :=
  (Flow.FromPlan.attempt (port p) p.context p.ops 56 (initial p)).bind fun result =>
    (observe p result).bind fun _ => .done result

def Checked (p : IteratorMutate.Program) (out : IteratorCells.End) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (execute p) ()) (Flow.VM.start (.done out) ())

theorem checked_iff : Checked p out ↔ Passed p out := by
  rw [Checked,Flow.VM.execution_iff,execute,Runs.bind_iff]
  constructor
  · rintro ⟨r,⟨⟩,run,more⟩
    obtain ⟨⟨⟩,⟨⟩,seen,returned⟩ := Runs.bind_iff.mp more
    rw [Flow.Linear.runs_iff,Flow.Linear.effect,Option.some.injEq,Prod.mk.injEq] at returned
    obtain ⟨rfl,_⟩ := returned
    rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,observe_iff] at seen
    have made := (Flow.FromPlan.attempt_iff (models p)).mp run
    exact ⟨made,ArrayFrom.sound made,seen⟩
  · rintro ⟨run,_,seen⟩
    rw [← observe_iff,← Flow.Linear.Query.trace,Flow.VM.execution_iff] at seen
    exact ⟨out,(),(Flow.FromPlan.attempt_iff (models p)).mpr run,
      Runs.bind_iff.mpr ⟨(),(),seen,Flow.Linear.runs_iff.mpr rfl⟩⟩

theorem unique {other : IteratorCells.End} (a : Checked p out) (b : Checked p other) :
    out = other := (checked_iff.mp a).unique (checked_iff.mp b)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p z

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorMutate.Pass strict effective :=
  ⟨fun ⟨ts,p,z,l,r,ran⟩ => ⟨ts,p,z,l,r,checked_iff.mp ran⟩,
    fun ⟨ts,p,z,l,r,ran⟩ => ⟨ts,p,z,l,r,checked_iff.mpr ran⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (IteratorMutate.passBoth bind comment lex read checked mode)

end JsProof.Test262.IteratorMutateComposition
