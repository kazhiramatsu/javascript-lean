import FlowAnnexConflictControl
import FlowAnnexEvalBindings
import Test262AnnexConflict

/-!
NoStrict Annex B.3.2.3. Outside probes surround the actual eval,
including declaration instantiation and release of the caller frame.
Inside probes observe the instantiated environment before it is released.
Both cases keep the ordinary heap effects of the nested block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexConflictComposition
open Objects Objects.Compound Flow.Linear AnnexConflict
open Values (Text)
open AnnexEval (State V Home Form)
open GeneratorMeta (ascii key)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {site : Site} {form : Form}
   {s t : State} {home : Home} {text : Text} {strict : Bool}


variable {p : AnnexConflict.Program}

def declarations (p : AnnexConflict.Program) :=
  AnnexEvalComposition.aliases .absent p.route.home true
    (aliases [⟨p.sample.site.boundary,.f⟩] p.sample.form.declarations)

theorem declarations_eq (p : AnnexConflict.Program) : store (declarations p) {} = some (ready p) := by
  rw [declarations,AnnexEvalComposition.aliases_eq]
  exact prepared (constrained _) ..

def release : Home → Code State Unit
  | .global => .done ()
  | .caller => modify fun s => {s with locals := {}}

theorem release_iff : Trace (release home) s () t ↔ restore home s = t := by
  rw [Trace,store_trace]
  cases home <;> exact Option.some.injEq _ _ |>.to_iff

def body (p : AnnexConflict.Program) := surround p.sample.form p.sample.site

def File (p : AnnexConflict.Program) (s t : State) : Prop :=
  match p.position with
  | .inside =>
    Trace (declarations p) {} () s ∧ Probe s p.probes.first ∧
      Trace (body p) s () t ∧ Probe t p.probes.second
  | .outside =>
    Probe {} p.probes.first ∧ Trace (declarations p) {} () s ∧ Trace (body p) s () t ∧
      ∃ u, Trace (release p.route.home) t () u ∧ Probe u p.probes.second

theorem file_iff : File p s t ↔
    Trace (declarations p) {} () s ∧
    Probe (match p.position with | .inside => s | .outside => {}) p.probes.first ∧
    Trace (body p) s () t ∧
    Probe (match p.position with
      | .inside => t | .outside => restore p.route.home t) p.probes.second := by
  unfold File
  cases p.position with
  | inside => exact Iff.rfl
  | outside =>
    constructor
    · rintro ⟨a,b,c,u,h,d⟩
      cases release_iff.mp h
      exact ⟨b,a,c,d⟩
    · rintro ⟨b,a,c,d⟩
      exact ⟨a,b,c,_,release_iff.mpr rfl,d⟩

theorem canonical (done : File p s t) : s = ready p ∧ t = after s := by
  obtain ⟨a,_,b,_⟩ := file_iff.mp done
  rw [Trace,store_trace,declarations_eq] at a
  exact ⟨(Option.some.inj a).symm,(scope_iff.mp b).final⟩

def Observed (p : AnnexConflict.Program) := ∃ s t, File p s t

theorem observed_iff : Observed p ↔ AnnexConflict.Observed p := by
  constructor
  · rintro ⟨s,t,done⟩
    obtain ⟨rfl,rfl⟩ := (show ready p = s ∧ after s = t from
      ⟨(canonical done).1.symm,(canonical done).2.symm⟩)
    obtain ⟨a,b,c,d⟩ := file_iff.mp done
    exact ⟨⟨_,.head _,constrained _,rfl⟩,AnnexEvalComposition.aliases_iff.mp a,
      probe_iff.mp b,scope_iff.mp c,unchanged c,probe_iff.mp d⟩
  · intro ok
    exact ⟨_,_,file_iff.mpr ⟨AnnexEvalComposition.aliases_iff.mpr ok.declarations,
      probe_iff.mpr ok.before,scope_iff.mpr ok.body,probe_iff.mpr ok.following⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  AnnexConflict.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexConflict.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexConflict.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem argument {src : String} (ok : Pass strict src) :
    ∃ ts p raw, LexedWith lex strict src ts ∧ source ts = some raw ∧ Linked raw p ∧
      File p (ready p) (after (ready p)) := by
  obtain ⟨_,ts,p,toks,read,s,t,done⟩ := ok
  obtain ⟨_,found,link⟩ := linked read
  obtain ⟨eq,eq'⟩ := canonical done
  subst t
  subst s
  exact ⟨_,_,_,toks,found,link,done⟩

end JsProof.Test262.AnnexConflictComposition
