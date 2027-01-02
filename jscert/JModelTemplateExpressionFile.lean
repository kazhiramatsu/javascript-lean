import JModelTemplateSubstitution
import Test262TemplateExpressions
import FlowSeries
import FlowLinearStore

/-!
Build declarations on the initial StringScripts heap. A nested literal
runs the same interpolation machine as the outer expression. Each
assertion observes a value or the thrown object's constructor before
the resulting heap is passed on.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateExpressionFile
open Test262
open TemplateExpressions (Atom Expr Declaration Probe Program atom declare observe evaluate
  textValue setup setup_iff render_iff runs_iff)
open StringScripts (World operations)
open Flow.Linear (Code effect store)
open AsyncMachine (Ends)

def bindName (d : Declaration) : Code World Unit := ImmutableMachine.put (fun h => declare h d)

theorem declarations {ds : List Declaration} {h t : World} :
    Ends (Flow.Series.compile bindName ds) h () t ↔ TemplateExpressions.Declared ds h t := by
  rw [← setup_iff,Ends,Flow.Linear.store_trace]
  suffices store (Flow.Series.compile bindName ds) h = setup h ds by rw [this]
  induction ds generalizing h with
  | nil => rfl
  | cons d ds ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then,setup]
    have one : store (bindName d) h = declare h d := by
      rw [bindName,ImmutableMachine.put,Flow.Linear.store_read]
      cases declare h d <;> rfl
    rw [one]
    cases declare h d with
    | none => rfl
    | some t => exact ih (h := t)

def leaf (a : Atom) : TemplateSubstitution.Part StringScripts.State GeneratorMeta.V :=
  .action (atom a) "template operand"

theorem primitive : TemplateSubstitution.Models leaf atom :=
  fun _ _ => Flow.Linear.action _ _ _

def input : TemplateSubstitution.Reader TemplateExpressions.Expr StringScripts.State
  | .atomic a => leaf a
  | .nested l =>
    TemplateSubstitution.proceed (TemplateSubstitution.render operations leaf l)
      fun text => .done (.normal (textValue text))

theorem expression : TemplateSubstitution.Models input TemplateExpressions.evaluate := by
  intro x h
  cases x with
  | atomic a => exact primitive a h
  | nested l =>
    rw [input,TemplateSubstitution.proceed_eq,
      TemplateSubstitution.rendered primitive,TemplateExpressions.evaluate]
    cases TemplateExpressions.Flow.evaluate operations atom l h with
    | none => rfl
    | some pair =>
      obtain ⟨c,t⟩ := pair
      cases c <;> rfl

def probe (q : Probe) : Code World Unit :=
  (TemplateSubstitution.render operations input q.literal).bind fun c =>
    .read fun t => Flow.Linear.fetch (guard (observe q.expected (c,t))) fun _ => .done ()

theorem effects (ps : List Probe) (h : World) :
    store (Flow.Series.compile probe ps) h = TemplateExpressions.run h ps := by
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then,probe,Flow.Linear.store_bind,TemplateSubstitution.rendered expression,
      ModuleLogic.assoc,TemplateExpressions.run]
    refine ModuleLogic.transition rfl ?_
    rintro ⟨c,t⟩
    rw [Flow.Linear.store_read,Flow.Linear.store_fetch,ModuleLogic.assoc]
    refine ModuleLogic.transition rfl ?_
    intro _
    exact ih t

def Evidence (p : TemplateExpressions.Program) :=
  p.probes ≠ [] ∧ ∃ h t, Ends (Flow.Series.compile bindName p.bindings) StringScripts.initial () h ∧
      Ends (Flow.Series.compile probe p.probes) h () t

theorem evidence {p : TemplateExpressions.Program} :
    Evidence p ↔ TemplateExpressions.Effects p :=
  and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr declarations (by rw [Ends,Flow.Linear.store_trace,effects,runs_iff]))

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    TemplateExpressions.Pass strict src ↔
      Accepted sys s TemplateExpressions.lex TemplateExpressions.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,evidence.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,evidence.mp d⟩⟩

end JsProof.JSCert.Registered.TemplateExpressionFile
