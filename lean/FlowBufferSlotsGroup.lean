import FlowDataViewEvents
import FlowLinearIsolate
import FlowLinearGuard
import Test262BufferSlots

/-!
Each independent binding allocates its slots, reads through the
inherited accessor, optionally detaches and reads a second time.
A counter advances only after a real read or transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSlotsComposition
open Values Objects Objects.Buffers Flow.Linear BufferSlots
open DataViewFlow (Trace)
variable {g : Group} {gs rest : List Group} {k : Accessor} {s t : Slots}
  {q : Family} {ty strict withHelper : Bool} {p : BufferSlots.Program} {r : Record}


def amount (d : Option Datum) := if d.isSome then 1 else 0

def report (k : Accessor) : Option Datum → Code Slots Nat
  | none => .done 0
  | some want => .read fun b =>
    fetch (Buffers.lookup k (realm k (some b) true) 4) fun result =>
      match result.1 with
      | .normal (.primitive v) => Flow.Linear.require (Harness.same v want = true) (.done 1)
      | _ => .blocked "expected primitive accessor value"

theorem report_iff {d : Option Datum} {n : Nat} :
    Trace (report k d) s n t ↔ Observes k s d ∧ n = amount d ∧ t = s := by
  rw [Trace,Flow.VM.execution_iff,← query_iff]
  cases d with
  | none =>
    constructor
    · intro run; cases run;exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩;exact .done
  | some want =>
    rw [report,Flow.Runs.read_iff,query,read_inherited,fetch]
    cases inspect k (some s) with
    | normal value =>
      cases value with
      | primitive v =>
        dsimp only
        rw [require_iff]
        exact and_congr_right fun _ => ⟨by intro done;cases done;exact ⟨rfl,rfl⟩,
          by rintro ⟨rfl,rfl⟩; exact .done⟩
      | _ => exact ⟨(fun h => by cases h),fun h => by cases h.1⟩
    | _ => exact ⟨(fun h => by cases h),fun h => by cases h.1⟩

def host : Option Datum → Code Slots Nat
  | none => .done 0
  | some _ => .read fun b => fetch b.detach fun off => .write off (.done 1)

theorem host_iff {d : Option Datum} {n : Nat} :
    Trace (host d) s n t ↔ transition s d = some t ∧ n = amount d := by
  rw [Trace,trace_iff]
  cases d with
  | none =>
    change some (0,s) = some (n,t) ↔ some s = some t ∧ n = 0
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
  | some v =>
    rw [host,effect,transition]
    cases s.detach with
    | none => exact ⟨(fun h => by cases h),fun h => by cases h.1⟩
    | some off =>
      change some (1,off) = some (n,t) ↔ some off = some t ∧ n = 1
      rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
      exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩

end JsProof.Test262.BufferSlotsComposition
