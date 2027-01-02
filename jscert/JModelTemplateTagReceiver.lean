import JModelTemplateTagApply

/-!
Bind this according to the actual caller mode for a plain function,
an arrow and a property reference. In the member case the base object
is the receiver passed to BindThis, independently of the mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateTagReceiver
open Test262 Test262.TemplateTags
open TemplateTags.Receiver
open TemplateValues (Segment)
open TemplateRegistry (World)
open TemplateCache (assign global)
open GeneratorMeta (V key)
open IsolatedRead
open AsyncMachine (Ends)
attribute [local congr] ModuleLogic.next ModuleLogic.transition

def call (strict arrow : Bool) (w : World) (g : Objects.Object) (s : Segment) (expect : V) :
    Job Receiver.Finished :=
  (demand (before w g arrow)).bind fun t =>
  (demand (guard (global t "fn" = some (Objects.Value.object (factory w).1)) : Option Unit)).bind
    fun _ =>
  (TemplateTagApply.apply (env t) (close w arrow) (pos arrow) (plain s)).bind fun a =>
  (demand (choose strict arrow a.after.heap .undef)).bind fun receiver =>
  (demand (assign t "context" receiver)).bind fun u =>
  (demand (guard (global u "context" = some expect) : Option Unit)).bind fun _ => .done ⟨a,u⟩

theorem call_eq (strict arrow : Bool) (w : World) (g : Objects.Object) (s : Segment) (expect : V) :
    extract (call strict arrow w g s expect) = Receiver.call strict arrow w g s expect := by
  simp only [call,Receiver.call,link,asked,TemplateTagApply.apply_eq,finish]
  rfl

def pair (strict undef : Bool) (x y : Segment) : Job Unit :=
  (call strict false home names x (expected undef)).bind fun a =>
  (call strict true a.call.after a.vars y (expected undef)).bind fun _ => .done ()

theorem paired {strict undef : Bool} {x y : Segment} :
    Ends (pair strict undef x y) () () () ↔ Receiver.Pair strict undef x y := by
  rw [trace,← Receiver.pair_iff]
  simp only [pair,Receiver.pair,link,call_eq,finish]
  rfl

def member (strict : Bool) (s : Segment) : Job Unit :=
  (demand (assign memberVars "obj" (.object slot.1))).bind fun g =>
  (demand (guard (global g "obj" = some (Objects.Value.object slot.1)) : Option Unit)).bind fun _ =>
  (demand (guard (ArrowBindings.property created.heap (.object slot.1) (key "fn") =
      some (Objects.Value.object tag.1)) : Option Unit)).bind fun _ =>
  (TemplateTagApply.apply (env g) created 0 (plain s)).bind fun a =>
  (demand (Objects.ArrayCallback.bindThis deny globalId strict a.after.heap
    (.object slot.1))).bind fun r =>
  (demand (assign g "context" r.1)).bind fun t =>
  (demand (guard (global t "context" = global t "obj") : Option Unit)).bind fun _ =>
  demand (guard (global t "obj" = some (Objects.Value.object slot.1)))

theorem member_eq (strict : Bool) (s : Segment) :
    extract (member strict s) = Receiver.member strict s := by
  simp only [member,Receiver.member,link,asked,TemplateTagApply.apply_eq]

theorem preserves {strict : Bool} {s : Segment} :
    Ends (member strict s) () () () ↔ ∃ g a t, Receiver.Member s g a t := by
  rw [trace,member_eq,Receiver.member_iff]

end JsProof.JSCert.Registered.TemplateTagReceiver
