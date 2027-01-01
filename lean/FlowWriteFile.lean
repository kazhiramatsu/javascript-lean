import FlowWriteBody

/-!
Each accepted assignment has a finite machine execution beginning with
this source's lexical and global environment. Strictness is the effective
mode, including a test runner's injected directive. The final heap, event
sequence, failure (if any) and assertion count are all preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AssignmentComposition
open Destructuring
open Destructuring.Write (Destination)
open BindingComposition (Code machine Exact next atomStep atomic value chain unavailable)

open BindingComposition (Evaluates Reply)

def program (d h : Bool) (p : Write.Program) : Code Unit :=
  next (atomStep (require (!(d && p.sloppyOnly)))) fun _ =>
    next (many (fun x => atomStep (Write.declaration x)) p.setup) fun _ =>
      next (attempt d h p) fun _ =>
        next (many (check h) p.after) fun _ =>
          atomStep (Write.finish p.pending)

theorem program_exact (d h : Bool) (p : Write.Program) :
    Exact machine (program d h p) (Write.run d h p) := by
  rw [program,Write.run]
  apply chain (atomic _)
  intro _
  apply chain (many_exact (fun _ => atomic _) _)
  intro _
  apply chain (attempt_exact _ _ _)
  intro _
  apply chain (many_exact (check_exact h) _)
  intro _
  exact atomic _

variable {strict helpers : Bool} {p : Write.Program} {s t : State} {out : Reply}

theorem execute_iff :
    Evaluates (program strict helpers p) s out t ↔
      (Write.run strict helpers p).run s = some (out,t) :=
  Flow.Effect.Implements.trace (program_exact _ _ _)

theorem execution_iff :
    Evaluates (program strict helpers p) (Write.begin p) (.ok ()) t ↔
      Write.Execution strict helpers p t :=
  execute_iff.trans Write.run_iff

theorem unique {u : State} {other : Reply}
    (left : Evaluates (program strict helpers p) s out t)
    (right : Evaluates (program strict helpers p) s other u) : out = other ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((execute_iff.mp left).symm.trans (execute_iff.mp right)))

theorem modes_iff {modes} :
    p.all modes helpers = true ↔
      ∀ d, modes.includes d = true →
        ∃ final, Evaluates (program d helpers p) (Write.begin p) (.ok ()) final := by
  rw [Write.modes_iff]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => execution_iff.symm

def Pass (helpers strict : Bool) (src : String) : Prop :=
  ∃ ts p t, LexedWith Write.lexAll strict src ts ∧
    Write.parse ts = some p ∧
    Evaluates (program strict helpers p) (Write.begin p) (.ok ()) t

theorem pass_iff {src : String} :
    Pass helpers strict src ↔ Write.Pass helpers strict src := by
  constructor
  · rintro ⟨ts,p,t,scan,read,ok⟩
    exact ⟨ts,p,t,scan,read,execution_iff.mp ok⟩
  · rintro ⟨ts,p,t,scan,read,ok⟩
    exact ⟨ts,p,t,scan,read,execution_iff.mpr ok⟩

end JsProof.Test262.AssignmentComposition
