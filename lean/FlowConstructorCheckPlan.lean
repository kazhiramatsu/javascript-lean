import FlowSeries
import Test262Constructors

/-!
The state counts only identities exposed by closed argument expressions,
as in Constructors.Arguments. A missing method, malformed setup or
unsupported gate blocks execution. A JavaScript TypeError is a distinct
successful VM result, and can be handled after argument effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ConstructorCheck
open Constructors
open Properties (Table Method)
open Values (Text Number)
open Flow (Runs)

variable {A B : Type} {sys : Flow.System Nat Empty Unit}
  {n m k : Nat} {now : Number} {p : Path} {a : Attempt} {form : Probe}
  {table : Table} {entry : Method} {names : List String}

abbrev Code (A : Type) := Flow.Plan Nat Empty Unit A
abbrev expansion : Flow.Expansion Nat Empty Unit := Empty.elim
abbrev system := Flow.plain expansion

def Trace (f : Code A) (n : Nat) (a : A) (m : Nat) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start f n) (Flow.VM.start (.done a) m)

variable {f : Code A} {x y : A} {z : B} {next : A → Code B}

theorem trace_iff : Trace f n x m ↔ Runs system f n x m := Flow.VM.execution_iff

theorem bind_iff : Trace (f.bind next) n z m ↔
    ∃ a mid, Trace f n a mid ∧ Trace (next a) mid z m := by
  rw [trace_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

theorem deterministic (one : Runs sys f n x m) (two : Runs sys f n y k) :
    x = y ∧ m = k := by
  induction one with
  | done => cases two; exact ⟨rfl,rfl⟩
  | read _ ih => cases two with | read ran => exact ih ran
  | write _ ih => cases two with | write ran => exact ih ran
  | request => contradiction

theorem unique (one : Trace f n x m) (two : Trace f n y k) : x = y ∧ m = k :=
  deterministic (trace_iff.mp one) (trace_iff.mp two)

def require (item : Option A) (reason : String) : Code A :=
  match item with
  | some value => .done value
  | none => .blocked reason

theorem require_iff {item : Option A} {reason : String} :
    Runs sys (require item reason) n x m ↔ item = some x ∧ n = m := by
  cases item with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some value =>
    rw [require,Runs.done_iff]
    exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl

def seq (first : Code Unit) (after : Code A) : Code A := first.bind fun _ => after

theorem seq_iff {first : Code Unit} : Runs sys (seq first f) n x m ↔
    ∃ mid, Runs sys first n () mid ∧ Runs sys f mid x m := by
  rw [seq,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,head,tail⟩ => ⟨_,head,tail⟩,fun ⟨_,head,tail⟩ => ⟨(),_,head,tail⟩⟩

end JsProof.Test262.ConstructorCheck
