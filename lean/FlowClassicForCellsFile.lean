import FlowClassicForCellsHistory
import Test262ClassicForCells

/-!
VM completion and the ordered address and answer observations together
recover all fields of the legacy cell history.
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


open ClassicForCells (lex parse check)
variable {strict : Bool} {src : String}

variable {p : ClassicForCells.Program}

def Observed (p : ClassicForCells.Program) : Prop :=
  Trace (run p.form) (launch p.form)
    (((result p.form).phase,(result p.form).exit),ClassicForCells.sites p.form,p.expected.map some)
    (result p.form).state

theorem observed_iff : Observed p ↔ ClassicForCells.Observed p := by
  rw [Observed,run_iff]
  constructor
  · intro h
    obtain ⟨addr,values⟩ := Prod.mk.inj h.2.1
    exact ⟨launched.mp (completed p.form),addr,ClassicForCells.values_at_exit _,values⟩
  · exact fun h => ⟨rfl,Prod.ext h.exactSites h.matched,rfl⟩

theorem check_iff : check p = true ↔ Observed p := ClassicForCells.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ ClassicForCells.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  ClassicForCells.replay (pass_iff.mp h)

end JsProof.Test262.ClassicForCellsComposition
