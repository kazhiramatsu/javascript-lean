import JModelTemplateRegistry
import JModelIsolatedRead
import FlowSeries
import FlowLinearStore
import Test262TemplateTailStep

/-!
Compile the stack schedule one action at a time. A normal factory
lookup returns to the old activation. Release is a separate instruction
before entry, with the registry request and decrement already computed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateTailStack
open Test262 Test262.TemplateTail
open Flow.Linear (Code store)
open IsolatedRead
open AsyncMachine (Ends)

def instruction (a : TemplateTail.Action) : Code TemplateTail.Stack Unit :=
  ImmutableMachine.put (transition a)

abbrev schedule := Flow.Series.compile instruction

theorem performed (xs : List TemplateTail.Action) (ks : TemplateTail.Stack) :
    store (schedule xs) ks = perform xs ks := by
  induction xs generalizing ks with
  | nil => rfl
  | cons a xs ih =>
    rw [schedule,Flow.Series.compile,Flow.Linear.store_then,instruction,ImmutableMachine.put,
      Flow.Linear.store_read,perform]
    cases transition a ks with
    | none => rfl
    | some t => exact ih t

def invoke (p : TemplateTail.Program) (c : TemplateTail.Context) : Job TemplateTail.Outcome :=
  (demand (TemplateTail.select p c)).bind fun target =>
  (demand (guard (target = Objects.Value.object (setup p).1) : Option Unit)).bind fun _ =>
  (sub c.world (TemplateRegistry.issue site TemplateValues.Template.base parts)).bind fun next =>
  (demand (c.bindings.get "n")).bind fun
  | .primitive (.number n) =>
    (demand (minusOne n)).bind fun d =>
    (sub c.stack (schedule (TemplateTail.schedule p))).bind fun moved =>
      .done (.next (activate p next.2 moved.2 target (.object next.1) d))
  | _ => .blocked "expected numeric counter"

theorem invoke_eq (p : TemplateTail.Program) (c : TemplateTail.Context) :
    extract (invoke p c) = TemplateTail.invoke p c := by
  rw [invoke,demand_link,TemplateTail.invoke]
  refine ModuleLogic.transition rfl ?_
  intro target
  rw [demand_link]
  refine ModuleLogic.transition rfl ?_
  intro _
  rw [link,box,TemplateRegistry.effect_eq]
  refine ModuleLogic.transition rfl ?_
  rintro ⟨i,t⟩
  rw [demand_link]
  refine ModuleLogic.transition rfl ?_
  intro v
  cases v with
  | primitive datum =>
    cases datum with
    | number n =>
      dsimp only
      rw [demand_link]
      refine ModuleLogic.transition rfl ?_
      intro d
      rw [link,box,Flow.Linear.store_effect,performed]
      cases perform (TemplateTail.schedule p) c.stack <;> rfl
    | _ => rfl
  | _ => rfl

def step (p : TemplateTail.Program) (c : TemplateTail.Context) : Job TemplateTail.Outcome :=
  (demand (c.bindings.get "n")).bind fun
  | .primitive (.number n) =>
    if n.strictEqual (.ofNat 0) then demand (TemplateTail.finish c) else invoke p c
  | _ => .blocked "expected numeric counter"

theorem step_eq (p : TemplateTail.Program) (c : TemplateTail.Context) :
    extract (step p c) = TemplateTail.step p c := by
  rw [step,demand_link,TemplateTail.step]
  refine ModuleLogic.transition rfl ?_
  intro v
  cases v with
  | primitive datum =>
    cases datum with
    | number n =>
      dsimp only
      cases n.strictEqual (.ofNat 0) with
      | false => exact invoke_eq p c
      | true => exact asked _
    | _ => rfl
  | _ => rfl

end JsProof.JSCert.Registered.TemplateTailStack
