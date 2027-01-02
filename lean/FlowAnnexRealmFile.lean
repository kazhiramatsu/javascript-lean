import FlowAnnexRealmEnvironment
import Test262AnnexRealm

/-!
The direct eval inherits caller strictness. Host evalScript starts
a new Script in the same realm. Its result is discarded before the
read of the newly initialized lexical binding. Both nested sources
are recovered by the original reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexRealmComposition
open Objects Flow.Linear
open AnnexEval (V Literal)
open GeneratorMeta (num key str ascii)
open AnnexRealm (Env Answer initial prior name functionValue lexicalSite blockSite canDeclare
  reserveGlobal boundGlobal)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t : Env} {v w : V} {strict : Bool} {result : Answer}


open AnnexRealm (check parse lex)
variable {p : AnnexRealm.Program} {src : String}
def host (v : V) : Code Env V :=
  (evaluate v).bind fun ok => insist ok (.done .undef)

theorem host_iff : Trace (host v) s w t ↔ AnnexRealm.hostScript s v = some (w,t) := by
  rw [Trace,trace_iff,host,AnnexLocalComposition.next (evaluate_eq ..),AnnexRealm.host_iff]
  cases canDeclare s with
  | false => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | true => exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨_,e⟩ => by cases e;rfl⟩

def run (strict : Bool) (v : V) : Code Env V :=
  (setup strict).bind fun _ =>
    (host v).bind fun _ => read.bind fun
    | .found a => .done a
    | _ => .blocked "unbound lexical name"

theorem executed (strict : Bool) (v : V) :
    Trace (run strict v) initial v (boundGlobal (prior strict) v) := by
  have ok := AnnexRealm.transfer strict v
  exact then_iff.mpr ⟨_,initial_trace strict,
    bind_iff.mpr ⟨_,_,host_iff.mpr ok.script,
      bind_iff.mpr ⟨_,_,read_iff.mpr ⟨ok.resumed,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩

theorem run_iff :
    Trace (run strict v) initial w t ↔ AnnexRealm.run strict v = some (w,t) := by
  rw [Trace,trace_iff,trace_iff.mp (executed strict v),AnnexRealm.transferred]

theorem global (strict : Bool) (v : V) :
    Trace read (prior strict) (if strict then .missing else .found functionValue) (prior strict) ∧
    Trace (host v) (prior strict) .undef (boundGlobal (prior strict) v) ∧
    Trace read (boundGlobal (prior strict) v) (.found v) (boundGlobal (prior strict) v) ∧
    (boundGlobal (prior strict) v).visible.own name =
      (if strict then none else some (.fresh functionValue)) := by
  have ok := AnnexRealm.transfer strict v
  exact ⟨read_iff.mpr ⟨ok.before,rfl⟩,host_iff.mpr ok.script,read_iff.mpr ⟨ok.resumed,rfl⟩,ok.own⟩

def Observed (strict : Bool) (p : AnnexRealm.Program) :=
  Trace (run strict p.value.value) initial p.input.expected.value
    (boundGlobal (prior strict) p.value.value)

theorem observed_iff : Observed strict p ↔ AnnexRealm.Observed strict p :=
  ⟨fun h => ⟨AnnexRealm.transfer ..,run_iff.mp h⟩,fun h => run_iff.mpr h.2⟩

theorem check_iff (strict : Bool) : check p = true ↔ Observed strict p :=
  (AnnexRealm.check_iff strict).trans observed_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_iff : Pass strict src ↔ AnnexRealm.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexRealm.replay (pass_iff.mp ok)

theorem arguments (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ AnnexRealm.Linked ts p ∧ Observed strict p := by
  obtain ⟨ts,p,toks,parsed,run⟩ := ok
  exact ⟨ts,p,toks,AnnexRealm.linked parsed,run⟩

end JsProof.Test262.AnnexRealmComposition
