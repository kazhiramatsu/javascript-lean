import FlowLexicalMemoryCell
import FlowLinearSnapshot
import Test262ClassicForCellsRun

/-!
The most recent capture wins, including a closure stored by the
last false test. Resolve addresses and invoke functions against
the supplied exit memory. Unbound observations remain visible.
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


abbrev World := ClassicForCells.State

def find {W : Type} (site : Site) : Table → Code W (Option Closure)
  | [] => .done none
  | (key,fn)::tail => .read fun _ => if site = key then .done (some fn) else find site tail

theorem find_eq {W : Type} (site : Site) (captures : Table) (s : W) :
    effect (find site captures) s = some (ClassicForCells.lookup site captures,s) := by
  induction captures with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨key,fn⟩ := pair
    rw [find,effect,ClassicForCells.lookup]
    by_cases hit : site = key
    · rw [ite_eq_left hit,ite_eq_left hit];rfl
    · rw [ite_eq_right hit,ite_eq_right hit];exact ih

def address (which : Site) : Code World (Option Address) :=
  .read fun s => (find which s.probes).bind fun
    | none => .done none
    | some f => LexicalInitComposition.resolve (none::f.env)

theorem address_eq (which : Site) (s : World) :
    effect (address which) s = some (s.address which,s) := by
  rw [address,effect,sequence,find_eq,ClassicForCells.State.address]
  cases ClassicForCells.lookup which s.probes with
  | none => rfl
  | some f => exact LexicalInitComposition.resolve_eq (none::f.env) s

def invoke {W : Type} (which : Site) (captures : Table) (parent : Environment)
    (memory : Memory) : Code W (Option Answer) :=
  let probe (x : Code Memory Answer) := (snapshot memory x).bind fun r => .done (r.map Prod.fst)
  match which with
  | .outside => probe (LexicalMemory.load parent)
  | site => (find site captures).bind fun
    | none => .done none
    | some f => probe (LexicalMemory.invoke f)

def response (which : Site) (captures : Table) (parent : Environment) (memory : Memory) :=
  match which with
  | .outside => ForOf.Lexical.load memory parent
  | site => (ClassicForCells.lookup site captures).bind fun f => f.invoke memory

theorem invoke_eq {W : Type} (which : Site) (captures : Table) (parent : Environment)
    (memory : Memory) (s : W) :
    effect (invoke which captures parent memory) s =
      some (response which captures parent memory,s) := by
  cases which with
  | outside =>
    rw [invoke,sequence,snapshot_eq,LexicalMemory.load_eq,response]
    cases ForOf.Lexical.load memory parent <;> rfl
  | _ =>
    dsimp only [invoke,response]
    rw [sequence,find_eq]
    cases ClassicForCells.lookup _ captures with
    | none => rfl
    | some f =>
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,snapshot_eq,LexicalMemory.invoke_eq]
      cases f.invoke memory <;> rfl

def call (which : Site) : Code World (Option Answer) :=
  .read fun s => invoke which s.probes s.cell.parent s.cell.memory

theorem call_eq (which : Site) (s : World) :
    effect (call which) s = some (s.invoke which,s) := by
  rw [call,effect,invoke_eq]
  cases which <;> rfl

end JsProof.Test262.ClassicForCellsComposition
