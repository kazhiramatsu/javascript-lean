import FlowLexicalMemory
import FlowLinearIsolate
import Test262ClassicForCellsCell

/-!
Operations on the projected binding of a lexical loop. The closure
captures the live address. A let-copy archives the previous value before
further writes, and a const-copy keeps the same cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalMemory
open Flow.Linear
open AnnexEvalComposition (Trace)
open LexicalInitComposition (resolve resolve_eq)
open ForOf.Lexical (Address Closure Local Memory Environment Answer Slot Atom)
variable {h t : Memory} {f : Closure} {env : Environment} {answer : Answer} {v : Atom}
open ClassicForCells (Cell)
variable {c d : Cell}


def current {W : Type} (c : Cell) : Code W Answer :=
  (isolate c.memory (invoke c.capture)).bind fun pair => .done pair.1

theorem current_eq {W : Type} (c : Cell) (s : W) :
    effect (current c) s = some (.normal c.value,s) := by
  rw [current,sequence,isolate_eq,invoke_eq,ClassicForCells.live]; rfl

def leave (c : Cell) := load c.parent

theorem leave_iff : Trace (leave c) c.memory answer c.memory ↔ c.leave = some answer :=
  load_iff.trans (and_iff_left rfl)

def copy : Code Cell Unit :=
  .read fun c => if c.fixed then .done () else .write {c with history := c.memory} (.done ())

def write (v : Atom) : Code Cell Unit :=
  .read fun c => if c.fixed then .blocked "write to fixed cell"
                 else .write {c with value := v} (.done ())

theorem copy_eq (c : Cell) : store copy c = some c.copy := by
  rw [copy,store_read,Cell.copy]
  cases c.fixed <;> rfl

theorem write_eq (v : Atom) (c : Cell) : store (write v) c = c.write v := by
  rw [write,store_read,Cell.write]
  cases c.fixed <;> rfl

theorem copied : Trace copy c () d ↔ c.copy = d := by
  rw [Trace,store_trace,copy_eq,Option.some.injEq]

theorem written : Trace (write v) c () d ↔ c.write v = some d := by
  rw [Trace,store_trace,write_eq]

theorem same_address (hit : Trace (write v) c () d) :
    Trace (invoke c.capture) d.memory (.normal v) d.memory ∧ c.address = d.address := by
  obtain ⟨val,eq⟩ := ClassicForCells.live_write (written.mp hit)
  exact ⟨invoke_iff.mpr ⟨val,rfl⟩,eq⟩

theorem archived (mutable : c.fixed = false) {a : Cell}
    (cloned : Trace copy c () d) (set : Trace (write v) d () a) :
    c.address ≠ a.address ∧ Trace (invoke c.capture) a.memory (.normal c.value) a.memory := by
  cases copied.mp cloned
  have change := written.mp set
  have different := (ClassicForCells.fresh mutable).1
  rw [← (same_address set).2]
  refine ⟨different,?_⟩
  rw [Cell.write] at change
  cases h : c.copy.fixed with
  | true => rw [h] at change; cases change
  | false =>
    rw [h] at change
    cases change
    have archived := ClassicForCells.freezes mutable v
    dsimp only at archived
    rw [h] at archived
    exact invoke_iff.mpr ⟨archived,rfl⟩

end JsProof.Test262.LexicalMemory
