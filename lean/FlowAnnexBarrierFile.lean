import FlowAnnexBarrierAssertions
import FlowAnnexBarrierControl
import Test262AnnexBarrier

/-!
Instantiate before testing the binding. The before assertions, scoped
action and after assertions share the entire state. Project out each
intermediate trace to recover the statement-level Run, including the
inactive alternative's descriptor and the exact checked count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexBarrierComposition
open Objects Flow.Linear AnnexBarrier
open AnnexEval (State Home V Form Block)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {home : Home} {path : List Layer} {x : AnnexEval.Name} {form : Form}
  {block : Block} {s t : State} {v : V} {strict : Bool}


variable {p : AnnexBarrier.Program} {u w : State}

def scriptPlan (p : AnnexBarrier.Program) : Code State Unit :=
  (instantiate p.home p.scope.path p.block.form).bind fun _ =>
    (observe p.home p.plan.before).bind fun _ =>
      (enter p.home p.scope p.block).bind fun _ => observe p.home p.plan.after

def File (p : AnnexBarrier.Program) (s u w t : State) :=
  Trace (instantiate p.home p.scope.path p.block.form) {} () s ∧
  Trace (observe p.home p.plan.before) s () u ∧
  Trace (enter p.home p.scope p.block) u () w ∧
  Trace (observe p.home p.plan.after) w () t

theorem file_iff : File p s u w t ↔ Run p s u w t := by
  rw [File,instantiate_iff,observe_iff,enter_equiv,observe_iff]
  exact ⟨fun ⟨a,b,⟨c,d⟩,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨h.init,h.before,⟨h.context,h.action⟩,h.after⟩⟩

theorem steps : Trace (scriptPlan p) {} () t ↔ ∃ s u w, File p s u w t := by
  unfold scriptPlan
  constructor
  · intro ok
    obtain ⟨_,a,next⟩ := then_iff.mp ok
    obtain ⟨_,b,next⟩ := then_iff.mp next
    obtain ⟨_,c,d⟩ := then_iff.mp next
    exact ⟨_,_,_,a,b,c,d⟩
  · rintro ⟨_,_,_,a,b,c,d⟩
    exact then_iff.mpr ⟨_,a,then_iff.mpr ⟨_,b,then_iff.mpr ⟨_,c,d⟩⟩⟩

theorem script_iff : Trace (scriptPlan p) {} () t ↔ Runs p t :=
  steps.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => file_iff)

def Observed (p : AnnexBarrier.Program) := ∃ t, Trace (scriptPlan p) {} () t

theorem observed_iff : Observed p ↔ ∃ t, Runs p t :=
  exists_congr fun _ => script_iff

theorem check_iff : check p = true ↔ Observed p :=
  AnnexBarrier.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexBarrier.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexBarrier.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem observes {src : String} (ok : Pass strict src) :
    ∃ ts p s u w t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      File p s u w t ∧ t.checked = p.plan.count ∧
      (p.plan = .missing ↔ p.scope ≠ .simple) ∧
      (∀ rhs, p.plan = .updated rhs → p.block.result.value = rhs.value) ∧
      Cell p.home .alternate t
        (if AnnexEval.Name.alternate ∈ p.block.form.declarations then some .undef else none) := by
  obtain ⟨_,ts,p,toks,parsed,t,run⟩ := ok
  obtain ⟨s,u,w,segments⟩ := steps.mp run
  have done := file_iff.mp segments
  exact ⟨_,_,_,_,_,_,toks,parsed,segments,done.count,done.classified,
    fun _ eq => (done.result eq).2,done.alternate⟩

end JsProof.Test262.AnnexBarrierComposition
