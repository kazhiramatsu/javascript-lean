import FlowAnnexPropertyObserve
import Test262AnnexProperty

/-!
The NoStrict source determines its route, probe flags and restore
policy. Both admitted eval routes have the same global variable
environment. Keep all four heap snapshots. The fresh, hidden and fixed
cases have different effects even when they all pass the helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexPropertyComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (Flags globalId realm)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u : State} {v : V} {strict undo : Bool} {flags : Flags}


open AnnexProperty (lex parse Linked check Steps Snapshots)
variable {p : AnnexProperty.Program} {out : State}

def execute (p : AnnexProperty.Program) : Code State Unit :=
  let k := p.input.initial
  (setup k p.body.form).bind fun _ =>
    (observe p.body.expected).bind fun _ =>
      (probe k.flags k.prior k.value).bind fun _ =>
        (publish k.flags p.body.form).bind fun fn =>
          (finish p.input fn).bind fun _ => alternate p.body.form

def Stages (p : AnnexProperty.Program) (s t u out : State) :=
  let k := p.input.initial
  Trace (setup k p.body.form) {} () s ∧
  Trace (observe p.body.expected) s () s ∧
  Trace (probe k.flags k.prior k.value) s () t ∧
  ∃ fn, Trace (publish k.flags p.body.form) t fn u ∧
    Trace (finish p.input fn) u () out ∧ Trace (alternate p.body.form) out () out

theorem stages_iff : Stages p s t u out ↔ Steps p s t u out := by
  constructor
  · rintro ⟨a,b,c,_,d,e,f⟩
    obtain ⟨published,rfl⟩ := publish_iff.mp d
    exact ⟨setup_iff.mp a,(observe_iff.mp b).1,probe_iff.mp c,published,
      finish_iff.mp e,(alternate_iff.mp f).1⟩
  · intro ok
    exact ⟨setup_iff.mpr ok.ready,observe_iff.mpr ⟨ok.checked,rfl⟩,probe_iff.mpr ok.verified,
      _,publish_iff.mpr ⟨ok.activated,rfl⟩,finish_iff.mpr ok.terminal,
      alternate_iff.mpr ⟨ok.alternate,rfl⟩⟩

theorem execute_stages :
    Trace (execute p) {} () out ↔ ∃ s t u, Stages p s t u out := by
  constructor
  · intro done
    obtain ⟨s,a,rest⟩ := then_iff.mp done
    obtain ⟨_,b,rest⟩ := then_iff.mp rest
    cases (observe_iff.mp b).2
    obtain ⟨t,c,rest⟩ := then_iff.mp rest
    obtain ⟨fn,u,d,rest⟩ := bind_iff.mp rest
    obtain ⟨_,e,f⟩ := then_iff.mp rest
    cases (alternate_iff.mp f).2
    exact ⟨s,t,u,a,b,c,fn,d,e,f⟩
  · rintro ⟨s,t,u,a,b,c,fn,d,e,f⟩
    exact then_iff.mpr ⟨s,a,then_iff.mpr ⟨s,b,then_iff.mpr ⟨t,c,
      bind_iff.mpr ⟨fn,u,d,then_iff.mpr ⟨out,e,f⟩⟩⟩⟩⟩

theorem execute_iff :
    Trace (execute p) {} () out ↔ AnnexProperty.execute p = some out :=
  execute_stages.trans ((exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => stages_iff).trans AnnexProperty.execute_iff.symm)

theorem deterministic {a b c d : State} (first : Stages p s t u out) (second : Stages p a b c d) :
    s = a ∧ t = b ∧ u = c ∧ out = d :=
  AnnexProperty.deterministic (stages_iff.mp first) (stages_iff.mp second)

def Observed (p : AnnexProperty.Program) := ∃ out, Trace (execute p) {} () out

theorem observed_iff : Observed p ↔ AnnexProperty.Observed p := by
  constructor
  · rintro ⟨out,ran⟩
    obtain ⟨_,_,_,steps⟩ := execute_stages.mp ran
    exact ⟨_,_,_,_,stages_iff.mp steps⟩
  · rintro ⟨s,t,u,out,steps⟩
    exact ⟨_,execute_stages.mpr ⟨_,_,_,stages_iff.mpr steps⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  AnnexProperty.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexProperty.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexProperty.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem argument {src : String} (ok : Pass strict src) :
    ∃ ts p s t u out, LexedWith lex strict src ts ∧ Linked ts p ∧ Stages p s t u out ∧
      Snapshots p.input.initial s t u out ∧
      p.body.expected.value = p.input.initial.value ∧
      p.input.last.map Literal.value =
        (if p.input.initial.prior then some (str "function") else none) := by
  obtain ⟨_,ts,p,toks,parsed,out,ran⟩ := ok
  obtain ⟨_,_,_,steps⟩ := execute_stages.mp ran
  exact ⟨_,_,_,_,_,_,toks,AnnexProperty.linked parsed,steps,(stages_iff.mp steps).result⟩

end JsProof.Test262.AnnexPropertyComposition
