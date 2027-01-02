import FlowWithScopeDispatch

/-!
Bridge the unbounded relation and the finite evaluator separately.
Execution at budget n corresponds to checking n+1 configurations.
The extra configuration is the final empty stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

open Flow.SmallStep (Path)
def terminal (s : World) : Machine := ⟨s,[],.signal .normal⟩
def Trace (m n : Machine) :=
  Flow.VM.Trace interpreter.machine.expand (Flow.VM.start (Flow.SmallStep.start Machine) m)
    (Flow.VM.start (.done ()) n)

theorem final_eq : interpreter.final m = true ↔ m = terminal m.state := Machine.done_iff

theorem path_ran :
    (∃ d, interpreter.Path m (terminal s) d) ↔ Ran m s := by
  constructor
  · rintro ⟨d,path⟩
    induction d generalizing m with
    | zero => cases path; exact .finished _
    | succ d ih =>
      cases path with
      | next edge rest => exact .more (edge_iff.mp edge) (ih rest)
  · intro ran
    induction ran with
    | finished => exact ⟨_,.here⟩
    | more step _ ih =>
      obtain ⟨_,tail⟩ := ih
      exact ⟨_,.next (edge_iff.mpr step) tail⟩

theorem trace_iff_ran : Trace m (terminal s) ↔ Ran m s := by
  rw [Trace,Flow.SmallStep.trace_iff,path_ran]
  exact ⟨And.left,fun ran => ⟨ran,rfl⟩⟩

theorem bounded {d : Nat} :
    execute d m = some s ↔ ∃ k, interpreter.Path m (terminal s) k ∧ k ≤ d := by
  induction d generalizing m with
  | zero =>
    constructor
    · intro hit
      rw [execute] at hit
      split at hit
      · cases hit
        exact ⟨0,Machine.done_iff.mp (by assumption) ▸ .here,Nat.zero_le _⟩
      · cases hit
    · rintro ⟨_,path,le⟩
      cases Nat.eq_zero_of_le_zero le
      cases path
      rfl
  | succ d ih =>
    constructor
    · intro hit
      rw [execute] at hit
      cases done : m.done with
      | true =>
        rw [done] at hit
        cases hit
        have same : m = terminal m.state := Machine.done_iff.mp done
        exact ⟨0,by rw [← same]; exact .here,Nat.zero_le _⟩
      | false =>
        rw [done] at hit
        obtain ⟨n,next,rest⟩ := GeneratorMeta.unpack hit
        obtain ⟨k,tail,le⟩ := (ih (m := n)).mp rest
        exact ⟨k+1,.next (edge_iff.mpr (.byRule next)) tail,Nat.succ_le_succ le⟩
    · rintro ⟨k,path,le⟩
      cases k with
      | zero => cases path; rfl
      | succ k =>
        cases path with
        | next edge tail =>
          have next := edge_iff.mp edge
          rw [execute,next.active]
          cases next with
          | byRule first =>
            exact GeneratorMeta.repack first (ih.mpr ⟨_,tail,Nat.le_of_succ_le_succ le⟩)

theorem budget {d : Nat} : Flow.Conditions.check interpreter.machine (d+1)
    (Flow.SmallStep.start Machine) (fun _ n => n = terminal s) m ↔ execute d m = some s := by
  rw [Flow.SmallStep.check_iff,bounded]
  exact ⟨fun ⟨_,k,path,_,le,eq⟩ => by cases eq; exact ⟨k,path,Nat.le_of_succ_le_succ le⟩,
    fun ⟨k,path,le⟩ => ⟨_,k,path,rfl,Nat.succ_le_succ le,rfl⟩⟩

theorem visit_iff :
    Flow.Visits interpreter.machine.expand (Flow.SmallStep.start Machine) m () n ↔
      ∃ d, interpreter.Path m n d := Flow.SmallStep.visit_iff

theorem diverges_iff :
    Flow.VM.Spins interpreter.machine.expand (Flow.VM.start (Flow.SmallStep.start Machine) m) ↔
      ∀ n d, interpreter.Path m n d → ∃ t, Step n t := by
  rw [Flow.SmallStep.spins_iff]
  exact ⟨fun live n k path => (live n k path).imp (fun _ => edge_iff.mp),
    fun live n k path => (live n k path).imp (fun _ => edge_iff.mpr)⟩

end JsProof.Test262.WithScopeComposition
