import FlowClassicForCellsLoop
import FlowClassEvents
import FlowClassicForFinish
import Test262ClassicForCellsHistory

/-!
All closure calls run in the actual final cell store. The caller can split
the observation lists at any prefix with Events.trace_append.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForCellsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForCells (Form Site Cell Table flag)
open ForOf (Exit Fault)
open ForOf.Lexical (Closure Environment Address Memory Atom Answer)
open ClassicForComposition (Actions Execution heads_iff deterministic)
open ClassicForCells (launch result steps)
variable {s t : World} {f : Form} {n : Nat} {r : ClassicFor.Final World}


open ClassicForCells (observed addresses calls)
open ClassicForComposition (finishAt finish_iff)

theorem responses {S A B : Type} {code : A → Code S B} {read : S → A → B}
    (h : ∀ x s, effect (code x) s = some (read s x,s)) (xs : List A) (s : S) :
    effect (Flow.Events.compile code xs) s = some (xs.map (read s),s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Events.compile,sequence,h]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,ih]
    rfl

abbrev Report := List (Option Address) × List (Option Answer)

def inspect (sites : List Site) : Code World Report :=
  (Flow.Events.compile address sites).bind fun locs =>
  (Flow.Events.compile call sites).bind fun values => .done (locs,values)

theorem inspect_eq (sites : List Site) (s : World) :
    effect (inspect sites) s = some ((sites.map s.address,sites.map s.invoke),s) := by
  rw [inspect,sequence,responses (read := ClassicForCells.State.address) address_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,responses (read := ClassicForCells.State.invoke) call_eq]
  rfl

def run (f : Form) : Code World (ClassicForComposition.Answer × Report) :=
  (finishAt (machine f) [] (steps f)).bind fun out =>
  (inspect (observed f)).bind fun log => .done (out,log)

theorem run_eq (f : Form) :
    effect (run f) (launch f) =
      some ((((result f).phase,(result f).exit),addresses f,calls f),(result f).state) := by
  rw [run,sequence,trace_iff.mp (finish_iff.mpr (completed f))]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,inspect_eq]
  rfl

theorem run_iff {log : Report} {exit : ClassicForComposition.Answer} :
    Trace (run f) (launch f) (exit,log) t ↔
    ((result f).phase,(result f).exit) = exit ∧ (addresses f,calls f) = log ∧
      (result f).state = t := by
  rw [Trace,trace_iff,run_eq,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq,and_assoc]

end JsProof.Test262.ClassicForCellsComposition
