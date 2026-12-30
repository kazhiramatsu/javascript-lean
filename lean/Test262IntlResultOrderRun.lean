import ObjectIntlResultCounter
import Test262IntlResultOrderRealm
import Test262IntlResultOrderRead
import Test262IntlResultOrderReady

/-!
Execution connects the source, actual constructor and initialized
receiver to the ordered array of names. There is no host premise for
the direct or notation profile. Only optional Collator extension keys
and components supplied by the chosen date pattern are conditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResultOrder
open Values Objects


open Objects.Intl
open Objects.Intl.ResultTable
open Scene (allocation ready frame args localeArg optionArg indexOps legacySlots)
open IntlConstruction (ops ctor proto calls)

def Program.keys (p : Program) := locale :: p.expected

structure Prepared (f : Form) : Prop where
  constructor : IntlConstruction.Selected f.service (frame f)
  proceed : ∀ A (next : Resolve.Continue Unit A),
    Allocate.begin f.service ctor (some ctor) (args f) (frame f)
      (Allocate.ordinary (ops (frame f))) (ops (frame f)) (fun _ => proto)
      (fun i _ => Resolve.start f.service indexOps (localeArg f) (optionArg f) next i) =
    next (allocation f).1 [] (optionArg f) (allocation f).2
  option : ∀ box, (Options.Site.mk f.service false).prepare box (allocation f).2 (optionArg f) =
      some ⟨.normal (ready f).1,(ready f).2,[]⟩
  reads : ∀ k ∈ Options.names f.service,
    Get calls (ready f).2 (ready f).1 (Options.field k) (.object (ready f).1) 2
      (.normal (Options.Record.read f.options k),(ready f).2)
  valid : Admissible f
  initialized : legacySlots f (allocation f).1 f.service.name = true

theorem prepared (f : Form) : Prepared f :=
  ⟨Scene.selected f,Scene.native f,Scene.accepted f,Scene.looked f,correct f,Scene.branded f⟩

def Assumption (p : Program) (host : Host) : Profile → Prop
  | .direct | .notation => True
  | .extensions | .matched => Compatible p.form host p.keys

def verify (profile : Profile) (p : Program) : Bool :=
  decide (p.form.profile = profile) && matchRows p.form.layout p.keys && p.keys.all p.form.assigned

def Observed (p : Program) (host : Host) :=
  ∀ (fill : Payload) (o : Legacy.Ops Unit) (enabled : Bool)
    (factory : Arrays.Factory Unit) (call : Calls Unit) (box : Assign.Boxing Unit),
    ∃ i t e u out j array,
      Execution p.form host fill o enabled (legacySlots p.form) (allocation p.form).1
        (ready p.form).2 factory call box p.expected i t e u out j array ∧
      ∃ source, out.heap.node e = some source ∧
        Arrays.lengthOf source = some (p.expected.length+1,true) ∧
        Counter source array (p.expected.length+1) 1

structure Passed (profile : Profile) (p : Program) : Prop where
  category : p.form.profile = profile
  constructor : Prepared p.form
  observers : ∀ host, Assumption p host profile → Observed p host

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  have category := of_decide_eq_true ok.1.1
  have beginning := prepared p.form
  refine ⟨category,beginning,?_⟩
  intro host valid fill o enabled factory call box
  have support : Compatible p.form host p.keys := by
    cases profile with
    | direct => exact automatic (.inl category) host _
    | «notation» => exact automatic (.inr category) host _
    | extensions | matched => exact valid
  have order : Ordered p.form host p.keys := by
    refine ⟨(layout p.form).filter _,(selects ok.1.2).survives _ ?_⟩
    intro k mem
    rw [Form.present,ok.2 k mem,support k mem]; rfl
  obtain ⟨i,t,e,u,out,j,array,exe⟩ := order.execution beginning.initialized (ready p.form).2
    fill o enabled factory call box
  exact ⟨i,t,e,u,out,j,array,exe,Execution.counted exe⟩

theorem Passed.unconditional {profile p} (step : Passed profile p)
    (standard : profile = .direct ∨ profile = .notation) (host : Host) : Observed p host := by
  apply step.observers
  rcases standard with rfl|rfl <;> exact True.intro

end JsProof.Test262.IntlResultOrder
