import FlowAnnexOverwriteAllocation
import FlowAnnexEvalAction
import Test262AnnexOverwrite

/-!
Both global routes resolve f after the block has run. The type query
does not mutate the heap, so resolving the name again for the call
yields the same function identity as the shared lookup in the source
model. The output includes the entire modified state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexOverwriteComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (realm original replacement writable prepared installed)
open GeneratorMeta (num key str ascii)
open Values (Text)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t : State} {old result : Text} {v kind : V} {strict : Bool}


open AnnexEvalComposition (get get_eq evaluate evaluate_eq invoke invoke_eq)
open AnnexOverwrite (lex parse check Linked)
variable {p : AnnexOverwrite.Program}

def observe (form : Form) (old result : Text) : Code State (V × V) :=
  (publish form old result).bind fun _ =>
    (get .global .f).bind fun x =>
      (evaluate x .functionType).bind fun kind =>
        (get .global .f).bind fun target =>
          (invoke target).bind fun returned => .done (kind,returned)

theorem observe_eq (form : Form) (old result : Text) :
    effect (observe form old result) {} =
      some ((str "function",.primitive (.text result)),installed form old result) := by
  obtain ⟨_,read,_,call⟩ := AnnexOverwrite.retained form old result
  rw [observe,resume,publish_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,get_eq,read]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,evaluate_eq,AnnexBinding.recognizable call]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,get_eq,read]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [sequence,invoke_eq,call];rfl

theorem observe_iff : Trace (observe form old result) {} (kind,v) t ↔
    AnnexOverwrite.run form old result = some (t,kind,v) := by
  rw [Trace,trace_iff,observe_eq,AnnexOverwrite.values]
  constructor <;> intro h <;> cases h <;> rfl

def Observed (p : AnnexOverwrite.Program) :=
  ∃ t, Trace (observe p.form p.input.old p.replacement) {}
    (p.input.kind.value,p.input.expected.value) t

theorem observed_iff : Observed p ↔ AnnexOverwrite.Observed p := by
  constructor
  · rintro ⟨t,ran⟩
    have eq := observe_iff.mp ran
    have final := (Prod.mk.inj (Option.some.inj
      ((AnnexOverwrite.values ..).symm.trans eq))).1
    subst t
    exact ⟨(AnnexOverwrite.before ..).1,(AnnexOverwrite.intact ..).2,
      (AnnexOverwrite.retained ..).1,(AnnexOverwrite.before p.input.old).2.2,eq⟩
  · intro ok
    exact ⟨_,observe_iff.mpr ok.observed⟩

theorem check_iff : check p = true ↔ Observed p :=
  AnnexOverwrite.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexOverwrite.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexOverwrite.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem argument {src : String} (ok : Pass strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ Linked ts p ∧
      Trace (observe p.form p.input.old p.replacement) {}
        (p.input.kind.value,p.input.expected.value) t ∧ original ≠ replacement ∧
      Trace (invoke original) t (.primitive (.text p.input.old)) t ∧
      Trace (invoke replacement) t (.primitive (.text p.replacement)) t := by
  obtain ⟨_,ts,p,lexed,parsed,t,ran⟩ := ok
  have publishDone : Trace (publish p.form p.input.old p.replacement) {} () t := by
    have eq := (Prod.mk.inj (Option.some.inj
      ((observe_eq ..).symm.trans (trace_iff.mp ran)))).2
    rw [Trace,store_trace,publish_eq,eq]
  exact ⟨_,_,_,lexed,AnnexOverwrite.linked parsed,ran,(retained publishDone).2⟩

end JsProof.Test262.AnnexOverwriteComposition
