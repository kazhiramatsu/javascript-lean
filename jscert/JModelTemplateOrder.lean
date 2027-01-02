import JModelTemplateArguments
import JModelTemplateRegistry
import Test262TemplateStepsOrder

/-!
The first template reads and increments while converting to text.
After resetting the counter slots, request the template object before
collecting uncoerced arguments. Finally observe the tag's increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateOrder
open Test262 Test262.TemplateSteps
open TemplateValues (site)
open GeneratorMeta (V num)
open ArrowBindings (Store)
open AsyncMachine (Ends)

def increment (name : String) : TemplateSubstitution.Part Unit V :=
  .action (post name) "increment of nonnumeric template variable"

theorem increments : TemplateSubstitution.Models increment post :=
  fun _ _ => Flow.Linear.action _ _ _

def setup : Flow.Linear.Code Store Unit :=
  (ImmutableMachine.put fun h => write h "tag" (.object Order.prepared.1)).bind fun _ =>
    ImmutableMachine.put fun t => write t "i" (num 0)

theorem setup_iff {h : Store} : Ends setup Order.prepared.2 () h ↔ Order.initial = some h := by
  rw [setup,ImmutableMachine.next,Order.initial]
  constructor
  · rintro ⟨u,a,b⟩
    rw [ImmutableMachine.update] at a b
    rw [a]
    exact b
  · intro ok
    obtain ⟨u,a,b⟩ := GeneratorMeta.unpack ok
    exact ⟨u,ImmutableMachine.update.mpr a,ImmutableMachine.update.mpr b⟩

structure Execution (p : Order.Case) (h t u : Store) (i : Objects.ObjectId)
    (w : TemplateRegistry.World) (v last : Store) (old : Objects.Completion V) : Prop where
  start : Ends setup Order.prepared.2 () h
  plain : Ends (TemplateSubstitution.render numeric increment p.first) h (.normal p.text) t
  reset : Ends (ImmutableMachine.put Order.reset) t () u
  request : Ends (TemplateRegistry.issue (site 0) TemplateValues.Template.base p.second.parts)
    (Order.fresh u) i w
  args : Ends (TemplateArguments.arguments increment p.second.rest) w.heap p.expected v
  call : Ends (increment "callCount") v old last
  check : Ends (ImmutableMachine.ask (fun h => TemplateSteps.read h "callCount"))
    last (num p.count) last

theorem execution_iff {p h t u i w v last old} :
    Execution p h t u i w v last old ↔ Order.Steps p h t u i w v last old := by
  have plain :
      Ends (TemplateSubstitution.render numeric increment p.first) h (.normal p.text) t ↔
        TemplateExpressions.Flow.Evaluates numeric Incremented p.first h (.normal p.text,t) := by
    rw [AsyncMachine.relation,Flow.Linear.runs_iff,TemplateSubstitution.rendered increments,
      TemplateExpressions.Flow.evaluate_iff post_iff]
  have call : Ends (increment "callCount") v old last ↔ Incremented "callCount" v (old,last) :=
    ImmutableMachine.action.trans (post_iff _ _ _)
  have issued := TemplateRegistry.issued (Order.empty_map u)
    (i := i) (t := w) (k := site 0) (p := TemplateValues.Template.base) (xs := p.second.parts)
  have collected := TemplateArguments.arguments_iff increments post_iff
    (xs := p.second.rest) (h := w.heap) (vs := p.expected) (t := v)
  constructor
  · intro yes
    exact ⟨setup_iff.mp yes.start,plain.mp yes.plain,ImmutableMachine.update.mp yes.reset,
      issued.mp yes.request,collected.mp yes.args,call.mp yes.call,(ImmutableMachine.query.mp yes.check).1⟩
  · intro ok
    exact ⟨setup_iff.mpr ok.start,plain.mpr ok.plain,ImmutableMachine.update.mpr ok.resetSlots,
      issued.mpr ok.template,collected.mpr ok.args,call.mpr ok.call,
      ImmutableMachine.query.mpr ⟨ok.check,rfl⟩⟩

def Evidence (p : Order.Case) := ∃ last h t u i w v old, Execution p h t u i w v last old

theorem observed {p : Order.Case} : Evidence p ↔ ∃ last, Order.Observed p last :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    execution_iff

end JsProof.JSCert.Registered.TemplateOrder
