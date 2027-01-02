import FlowClassicForCellsLookup
import FlowClassicForFinish
import FlowClassicForDeterminism

/-!
The VM checks writes to mutable lexical slots. The equivalence is
scoped to source launches, all of which create a let binding.
Arbitrary fixed cells are rejected on write.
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


def change (op : Code Cell Unit) : Code World Unit :=
  .read fun s => (isolate s.cell op).bind fun pair =>
    .write {s with cell := pair.2} (.done ())

theorem change_eq (op : Code Cell Unit) (s : World) :
    store (change op) s = (store op s.cell).map fun c => {s with cell := c} := by
  rw [change,store_read,store_bind,isolate_eq,store_effect]
  cases store op s.cell <;> rfl

theorem rejected (fixed : s.cell.fixed = true) (v : Atom) :
    ¬Trace (change (LexicalMemory.write v)) s () t := by
  rw [Trace,store_trace,change_eq,LexicalMemory.write_eq,Cell.write,fixed]
  intro h;cases h

def save (which : Site) : Code World Unit := .read fun s =>
  .write {s with probes := (which,s.cell.capture)::s.probes} (.done ())

def prepare : Form → Code World Unit
  | .change .. => save .before
  | .opening .. => save .decl
  | _ => .done ()

def setup (x : Code World Unit) : Code World (Except Fault Unit) := x.bind fun _ => .done (.ok ())

def guardValue : Form → Code World (Except Fault Objects.Value)
  | .boundary .. => .read fun s =>
    (find .second s.probes).bind fun prior => .done (.ok (flag prior.isNone))
  | .closing .. => (save .test).bind fun _ => .read fun s => .done (.ok (flag s.enabled))
  | .opening .. => .read fun s =>
    if s.enabled then (save .test).bind fun _ => .done (.ok (.object 0)) else .done (.ok (flag false))
  | .change _ x => .read fun s =>
    if s.enabled then
      (change (LexicalMemory.write x)).bind fun _ =>
        (save .test).bind fun _ => .done (.ok (.object 0))
    else .done (.ok (flag false))

def body : Form → Code World Exit
  | .boundary .. => .read fun s =>
    (find .first s.probes).bind fun prior =>
      (save (if prior.isNone then .first else .second)).bind fun _ =>
        .read fun u => .write {u with carried := some u.cell.capture} (.done (.normal none))
  | _ => (save .body).bind fun _ =>
    .read fun u => .write {u with enabled := false} (.done (.normal (some (.bool false))))

def update : Form → Code World Unit
  | .boundary _ x => change (LexicalMemory.write x)
  | _ => save .update

def machine (f : Form) : Actions World where
  init := setup (prepare f)
  copy := setup (change LexicalMemory.copy)
  test := guardValue f
  body := body f
  increment := setup (update f)

theorem completed (f : Form) :
    Execution (machine f) [] (steps f) (launch f) (result f) := by
  rw [← heads_iff,trace_iff]
  cases f <;> rfl

theorem launched :
    Execution (machine f) [] n (launch f) r ↔
      ClassicFor.Execution (ClassicForCells.loop f) [] n (launch f) r := by
  constructor
  · intro ran
    obtain ⟨rfl,rfl⟩ := ClassicForComposition.deterministic (completed f) ran
    exact ClassicForCells.exact f
  · intro ran
    obtain ⟨rfl,rfl⟩ := (ClassicForCells.exact f).deterministic ran
    exact completed f

end JsProof.Test262.ClassicForCellsComposition
