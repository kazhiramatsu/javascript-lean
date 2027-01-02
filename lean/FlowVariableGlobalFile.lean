import FlowVariableGlobalAssign
import FlowVariableGlobalWalk

/-!
Only the deletion profile accepts a sloppy-only source. Assignment
certificates expose the exact final global object. Enumeration
certificates retain the live final heap and all emitted keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableGlobalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap)
open Values (Text)
open GeneratorMeta (V key ascii num flag)
open FunctionResolutionComposition (fill fill_eq self self_eq write write_eq read_eq erase erase_eq)
open VariableGlobal (Reference Mode world global literal cursor marker attributes)
variable {p : VariableGlobal.Program} {mode : Mode} {g t : Object} {x : String}
  {h u : Heap Unit} {v : V} {name prop : Text}

open VariableGlobal (allowed check read lex)

def Observed : VariableGlobal.Program → Prop
  | .alias x v prop name =>
    Trace (useField x v prop name) {} () (VariableGlobal.store x (literal v))
  | .deletion x v name prop =>
    Trace (useDelete x v name prop) {} () (VariableGlobal.store x (literal v))
  | .numeric x v expected =>
    Trace (numeric x v expected) {} () (VariableGlobal.store x (num v))
  | .loop x => ∃ t, Trace (enumerate x) (world {}) (VariableGlobal.keys x) t

theorem checked (b : Bool) (g : Object) :
    ((if b then some g else none) = some g) ↔ b = true := by
  cases b
  · exact ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem check_iff : check p = true ↔ Observed p := by
  cases p with
  | alias => rw [Observed,Trace,store_trace,field_result,checked,check]
  | deletion => rw [Observed,Trace,store_trace,delete_result,checked,check]
  | numeric => rw [Observed,Trace,store_trace,numeric_result,checked,check]
  | loop => exact enumerated_iff.symm

theorem observed_iff : Observed p ↔ VariableGlobal.Observed p :=
  check_iff.symm.trans VariableGlobal.check_iff

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧ ∃ ts p, LexedWith lex strict source ts ∧
    read mode ts = some p ∧ Observed p

theorem pass_iff {strict source} : Pass mode strict source ↔ VariableGlobal.Pass mode strict source :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) := by
  refine ⟨?_,ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩
  cases strict <;> rfl

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {mode strict source} (ok : Pass mode strict source) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lex strict source ts ∧ read mode ts = some p ∧ check p = true := by
  obtain ⟨permitted,ts,p,lexed,parsed,observed⟩ := ok
  refine ⟨?_,ts,p,lexed,parsed,check_iff.mpr observed⟩
  intro h
  subst strict
  exact of_decide_eq_true permitted

theorem no_strict_delete (source) : ¬Pass .sloppy true source := by
  intro bad
  cases (replay bad).1 rfl

end JsProof.Test262.VariableGlobalComposition
