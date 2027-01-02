import FlowAnnexEvalCall
import Test262AnnexEval

/-!
This entry admits only non-strict Scripts. It assumes the original eval
intrinsic, host permission for the authenticated argument, and the same
pristine global projection as AnnexEval. The expected assertion count is
derived from the execution. Distinct result states cannot be interchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


open AnnexEval (lex parse outer Decoded legacy total check)

def File (p : AnnexEval.Program) (v : Option V) (s : State) : Prop :=
  Trace (execute p) {} v s ∧ v.getD .undef = .undef ∧ 0 < s.checked

def Observed (p : AnnexEval.Program) : Prop := ∃ v s, File p v s

theorem count_file (ran : File p value s) : s.checked = total p :=
  (execute_iff.mp ran.1).count

theorem file_iff :
    File p value s ↔ AnnexEval.Execution p (value,s) ∧
      value.getD .undef = .undef ∧ s.checked = total p ∧ 0 < s.checked :=
  ⟨fun h => ⟨execute_iff.mp h.1,h.2.1,count_file h,h.2.2⟩,
    fun h => ⟨execute_iff.mpr h.1,h.2.1,h.2.2.2⟩⟩

theorem observed_iff : Observed p ↔ AnnexEval.Observed p := by
  constructor
  · rintro ⟨v,s,ok⟩
    exact ⟨(v,s),file_iff.mp ok⟩
  · rintro ⟨⟨v,s⟩,ok⟩
    exact ⟨v,s,file_iff.mpr ok⟩

theorem check_iff : check p = true ↔ Observed p := AnnexEval.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexEval.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexEval.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem argument {src : String} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ outer ts = some p.script ∧
      Decoded p.script.argument p.body ∧ (legacy p.body).isEmpty = false ∧
      ∃ v s, File p v s ∧ s.checked = total p := by
  obtain ⟨_,ts,p,toks,read,v,s,done⟩ := ok
  obtain ⟨shape,decoded,names⟩ := AnnexEval.parsed read
  exact ⟨ts,p,toks,shape,decoded,names,v,s,done,count_file done⟩

end JsProof.Test262.AnnexEvalComposition
