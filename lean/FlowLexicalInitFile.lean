import FlowLexicalInitReport
import Test262LexicalInit

/-!
Each admitted source works for both strictness choices and both Annex B
policies, with arbitrary outer cells. The script runs once. Two optional
closure probes start independently at the caught and final stores. Their
writes are observed in their own poststates, never in the script store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalInitComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open LexicalInit (Chain Store Site Fault Access Exit)
variable {s t u : Store} {caller strict : Bool} {v : V}
  {k : Site} {chain : Chain} {op : Access} {result : LexicalInit.Exit}

open LexicalInit (Expression Closure plusOne Body)
variable {e : Expression} {f : Closure} {fixed : Bool}
open LexicalInit (initialValue env ErrorKind)
variable {p : LexicalInit.Program} {fault : Fault}
open LexicalInit (Report target visible afterwards)
variable {annex : Bool} {r : Report}


open LexicalInit (lex parse check conclusion)
variable {src : String}

def Recalled (f : Closure) (r : Report) (i : Site) (fixed : Bool) :=
  Trace (call f) r.atCatch (.error (.temporal i)) r.atCatch ∧
  let later := afterwards i fixed r.finalStore f.body
  Trace (call f) r.finalStore later.1 later.2

theorem recalled_iff : Recalled f r k fixed ↔
    f.call r.atCatch = some (.error (.temporal k),r.atCatch) ∧
    f.call r.finalStore = some (afterwards k fixed r.finalStore f.body) :=
  and_congr call_iff call_iff

def Scenario (p : LexicalInit.Program) (strict annex : Bool) (i : Site)
    (parent : Chain) (s : Store) :=
  ∃ r, Trace (run p strict annex i parent) s r r.finalStore ∧
    r = target p strict annex i s ∧ r.error = .temporal i ∧
    LexicalInit.lookup i r.atCatch = some ⟨p.fixed,.tdz⟩ ∧
    (∀ j, i ≠ j → LexicalInit.lookup j r.finalStore = LexicalInit.lookup j s) ∧
    ∀ b, p.use = .closure b → Recalled ⟨env p i parent,strict,b⟩ r i p.fixed

theorem scenario_iff :
    Scenario p strict annex k chain s ↔ LexicalInit.Scenario p strict annex k chain s := by
  apply exists_congr
  intro r
  refine and_congr (run_iff.trans ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩) ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact forall_congr' fun _ => imp_congr Iff.rfl recalled_iff

def Observed (p : LexicalInit.Program) :=
  p.allowed = true ∧ conclusion p = some .undef ∧
    ∀ strict annex k chain s, Scenario p strict annex k chain s

theorem observed_iff : Observed p ↔ LexicalInit.Observed p := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => scenario_iff

theorem check_iff : check p = true ↔ Observed p := LexicalInit.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff : Pass strict src ↔ LexicalInit.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  LexicalInit.replay (pass_iff.mp h)

theorem effects (h : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      ∀ mode annex k parent s, Scenario p mode annex k parent s := by
  obtain ⟨ts,p,lexed,parsed,ok⟩ := h
  exact ⟨ts,p,lexed,parsed,ok.2.2⟩

end JsProof.Test262.LexicalInitComposition
