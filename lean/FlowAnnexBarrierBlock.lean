import FlowAnnexBarrierLayer
import FlowAnnexConflictScope

/-!
Run the lexical function allocation even if a layer disallows copying.
The reference chosen for the copy is the function atop the block
frame. Its outer binding is restored on return. Only the optional alias
write targets the surrounding variable environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBarrierComposition
open Objects Flow.Linear AnnexBarrier
open AnnexEval (State Home V Form Block)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {path : List Layer} {x : AnnexEval.Name} {form : Form}
  {block : Block} {s t : State} {v : V} {strict : Bool}


open AnnexEvalComposition (choose choose_eq write write_eq get get_eq invoke invoke_eq)
open AnnexConflictComposition (push push_eq)
open AnnexConflict (Inner leave shadow)

def localFunction (outer : V) (b : AnnexEval.Literal) : Code State V :=
  .read fun s =>
    (isolate (Inner.mk [outer] s) (push b)).bind fun out =>
      fetch out.2.env.head? fun f =>
        let restored := leave out.2
        insist (decide (restored.env.head? = some outer))
          (.write (leave restored).state (.done f))

theorem local_eq (outer : V) (b : AnnexEval.Literal) (s : State) :
    effect (localFunction outer b) s =
      some ((AnnexEval.enter s b).localF,(AnnexEval.enter s b).state) := by
  rw [localFunction,effect,sequence,isolate_eq,push_eq]
  change effect (insist (decide (some outer = some outer))
    (.write (AnnexEval.enter s b).state (.done (AnnexEval.enter s b).localF))) s = _
  rw [decide_eq_true rfl]
  rfl

def execute (home : Home) (path : List Layer) (block : Block) (outer : V) : Code State Unit :=
  (permits .f path).bind fun copy =>
    (choose block.form.control).bind fun
    | .f => (localFunction outer block.result).bind fun f =>
      if copy then write home .f f else .done ()
    | .alternate => .blocked "inactive declaration"

theorem execute_eq (home : Home) (path : List Layer) (block : Block) (v : V) (s : State) :
    store (execute home path block v) s = enterBlock home path block s := by
  have selected : effect (choose block.form.control) s = some (.f,s) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [execute,store_continue (permits_eq ..),store_continue selected]
  dsimp only
  rw [store_continue (local_eq ..),enterBlock]
  cases eligible path .f with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,write_eq,AnnexEval.executeBlock,AnnexEval.selects]

theorem execute_iff : Trace (execute home path block v) s () t ↔ Entered home path block s t := by
  rw [Trace,store_trace,execute_eq,enter_iff]

theorem callable (done : Trace (execute home path block v) s () t) :
    Trace (invoke (AnnexEval.enter s block.result).localF) t block.result.value t := by
  rw [Trace,trace_iff,invoke_eq,(execute_iff.mp done).call]
  rfl

theorem published (done : Trace (execute home path block v) s () t)
    (yes : Trace (permits .f path) s true s) :
    Trace (get home .f) t (AnnexEval.enter s block.result).localF t := by
  rw [Trace,trace_iff,get_eq,(execute_iff.mp done).published (permits_iff.mp yes).1]
  rfl

theorem hidden (done : Trace (execute home path block v) s () t)
    (no : ¬Trace (permits .f path) s true s) :
    t.globals = s.globals ∧ t.locals = s.locals ∧ t.checked = s.checked :=
  (execute_iff.mp done).framed (fun permit => no (permits_iff.mpr ⟨permit,rfl⟩))

end JsProof.Test262.AnnexBarrierComposition
