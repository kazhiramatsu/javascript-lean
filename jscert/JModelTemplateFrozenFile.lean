import JModelTemplateInvocation
import Test262TemplateFrozen

/-!
Check the raw pointer and descriptor probes on the heap returned by
the actual tag call. For either nonextensible array, execute the write
in each mode and read the property back on the unchanged heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateFrozenFile
open Test262 Test262.TemplateFrozen
open TemplateCache (assign global)
open GeneratorMeta (Store V key)
open IsolatedRead
open AsyncMachine (Ends)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

def checks (e : TemplateFrozen.Event) : List Probe.Check → Job Unit
  | [] => .done ()
  | q::qs => (demand (Probe.probe e.world.heap e.pointer q)).bind fun _ => checks e qs

theorem checks_eq (e : TemplateFrozen.Event) (qs : List Probe.Check) :
    extract (checks e qs) = Probe.all e.world.heap e.pointer qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [checks,demand_link,Probe.all]
    exact ModuleLogic.transition rfl (fun _ => ih)

def inspect (e : TemplateFrozen.Event) : TemplateFrozen.Program → Job Unit
  | .check _ _ _ probes => checks e probes
  | .add .. =>
    (demand (missing e.world.heap e.pointer prop e.world.heap.nodes.length)).bind fun _ =>
      demand (missing e.world.heap (e.pointer+1) prop e.world.heap.nodes.length)

theorem inspect_eq (e : TemplateFrozen.Event) (p : TemplateFrozen.Program) :
    extract (inspect e p) = TemplateFrozen.verify e p := by
  cases p with
  | check => exact checks_eq _ _
  | add =>
    rw [inspect,demand_link,TemplateFrozen.verify]
    exact ModuleLogic.transition rfl fun _ => asked _

def program (p : TemplateFrozen.Program) : Job Unit :=
  (demand (vars p)).bind fun g =>
  (TemplateInvocation.invoke (initial p).2 site TemplateValues.Template.base p.body noVars).bind
    fun e =>
  (demand (assign g "templateObject" (.object e.pointer))).bind fun t =>
  (demand (guard (global t "templateObject" = some (Objects.Value.object e.pointer)) :
    Option Unit)).bind fun _ =>
  (demand (guard (ArrowBindings.property e.world.heap (.object e.pointer) (key "raw") =
    some (Objects.Value.object (e.pointer+1))) : Option Unit)).bind fun _ =>
  inspect e p

theorem effects {p : TemplateFrozen.Program} : Ends (program p) () () () ↔ Effects p := by
  rw [trace,← execute_iff]
  simp only [program,execute,link,asked,TemplateInvocation.invoke_eq,inspect_eq]

def Rejected (h : Store) (i : Objects.ObjectId) :=
  ∀ ops : Objects.Calls Unit,
    Ends (Flow.Plan.action (fun t => assignTo ops false t i prop value h.nodes.length)
      "sloppy write") h (.normal value) h ∧
    Ends (Flow.Plan.action (fun t => Objects.strictSet ops t i prop value (.object i)
      h.nodes.length) "strict write") h .typeError h ∧
    Ends (Flow.Plan.action (fun t => Objects.get ops t i prop (.object i) h.nodes.length)
      "frozen read") h (.normal .undef) h

theorem unchanged {h : Store} {i} (m : Missing h i prop h.nodes.length) : Rejected h i := by
  intro ops
  obtain ⟨sloppy,strict,get⟩ := m.unchanged ops value
  exact ⟨ImmutableMachine.action.mpr sloppy,ImmutableMachine.action.mpr strict,
    ImmutableMachine.action.mpr (Objects.get_iff.mp get)⟩

theorem refused {strict : Bool} {part : TemplateValues.Segment}
    (done : Ends (program (.add strict part)) () () ()) :
    ∃ g e t, Run (.add strict part) g e t ∧
      Rejected e.world.heap e.pointer ∧ Rejected e.world.heap (e.pointer+1) := by
  obtain ⟨g,e,t,run⟩ := effects.mp done
  have rejected := run.verified
  rw [Seen] at rejected
  exact ⟨g,e,t,run,unchanged rejected.1,unchanged rejected.2⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {m : TemplateFrozen.Mode} {strict : Bool} {src : String} :
    TemplateFrozen.Pass m strict src ↔ m.includes strict = true ∧
      Accepted sys s TemplateFrozen.lex (TemplateFrozen.read m) strict src
        (fun p => Ends (program p) () () ()) := by
  rw [accepted_iff]
  exact ⟨fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,effects.mpr d⟩,
    fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,effects.mp d⟩⟩

end JsProof.JSCert.Registered.TemplateFrozenFile
