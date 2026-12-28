import Test262TemplateFrozenProbe

/-!
The ordinary identity-capturing tag stores its first actual argument in the global binding. Its two arrays are identified by their GetTemplateObject allocation, including array length, cooked and raw cells, and frozen integrity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFrozen
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (Holds)
open TemplateValues.Template (cooked raw frozen)

open TemplateCache.Invoke (Code Env Arg invoke Called invoke_iff)
abbrev Mode := Destructuring.Write.Modes

inductive Program where
  | add (strict : Bool) (part : Segment)
  | check (left right : Segment) (n : Nat) (probes : List Probe.Check)
  deriving Lean.ToExpr

def Program.mode : Program → Mode
  | .add true _ => .strict
  | .add false _ => .sloppy
  | .check .. => .both

def Program.body : Program → Code
  | .add _ part => ⟨part,[]⟩
  | .check left right n _ => ⟨left,[(.value (num n),right)]⟩

def Program.tag : Program → String
  | .add .. => ""
  | .check .. => "tag"

def initial (p : Program) := closure TemplateValues.Template.start p.tag 1

theorem ready (p : Program) : Coherent (initial p).2 :=
  (allocated ..).1.coherent (TemplateCache.empty _)

def vars (p : Program) : Option Object := do
  match p with
  | .add .. => do
    let g := VariableHoist.allocate false (["templateObject","threwError"].map key)
    let g ← assign g "templateObject" (.primitive .null)
    assign g "threwError" (.primitive (.flag false))
  | .check .. => do
    let g := VariableHoist.allocate false (["tag","templateObject"].map key)
    let g ← assign g "tag" (.object (initial p).1)
    guard (global g "tag" = some (Objects.Value.object (initial p).1))
    pure g

def noVars : Env := fun _ => none

abbrev Event := TemplateCache.Invoke.Result

def verify (e : Event) : Program → Option Unit
  | .add .. => do
    missing e.world.heap e.pointer prop e.world.heap.nodes.length
    missing e.world.heap (e.pointer+1) prop e.world.heap.nodes.length
  | .check _ _ _ probes => Probe.all e.world.heap e.pointer probes

def Seen (e : Event) : Program → Prop
  | .add .. =>
    Missing e.world.heap e.pointer prop e.world.heap.nodes.length ∧
    Missing e.world.heap (e.pointer+1) prop e.world.heap.nodes.length
  | .check _ _ _ probes => ∀ q ∈ probes, Probe.Verified e.world.heap e.pointer q

theorem verify_iff : verify e p = some () ↔ Seen e p := by
  cases p with
  | add =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,first,second⟩ := unpack ok
      exact ⟨missing_iff.mp first,missing_iff.mp second⟩
    · rintro ⟨one,two⟩
      exact repack (missing_iff.mpr one) (missing_iff.mpr two)
  | check => exact Probe.all_iff

def site : Site := ⟨0,0,0⟩

def execute (p : Program) : Option Unit := do
  let g ← vars p
  let e ← invoke (initial p).2 site base p.body noVars
  let t ← assign g "templateObject" (.object e.pointer)
  guard (global t "templateObject" = some (Objects.Value.object e.pointer))
  guard (property e.world.heap (.object e.pointer) (key "raw") =
    some (Objects.Value.object (e.pointer+1)))
  verify e p

structure Run (p : Program) (g : Object) (e : Event) (t : Object) : Prop where
  opened : vars p = some g
  called : Called (initial p).2 site base p.body noVars e
  stored : assign g "templateObject" (.object e.pointer) = some t
  read : global t "templateObject" = some (.object e.pointer)
  rawSlot : property e.world.heap (.object e.pointer) (key "raw") = some (.object (e.pointer+1))
  verified : Seen e p

def Effects (p : Program) := ∃ g e t, Run p g e t

theorem execute_iff : execute p = some () ↔ Effects p := by
  constructor
  · intro ok
    obtain ⟨g,init,ok⟩ := unpack ok
    obtain ⟨e,call,ok⟩ := unpack ok
    obtain ⟨t,wrote,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,raw,ok⟩ := unpack ok
    exact ⟨g,e,t,init,(invoke_iff (ready p)).mp call,wrote,allowed read,
      allowed raw,verify_iff.mp ok⟩
  · rintro ⟨g,e,t,init,call,wrote,read,raw,verify⟩
    exact repack init (repack ((invoke_iff (ready p)).mpr call) (repack wrote
      (repack (permit read) (repack (permit raw) (verify_iff.mpr verify)))))

theorem Run.arrays (ok : Run p g e t) :
    Live e.world.heap base e.pointer p.body.parts ∧
    Holds .frozen (cooked base p.body.parts (e.pointer+1)) ∧
    Holds .frozen (raw base p.body.parts) ∧
    Get FunctionNew.deny e.world.heap e.pointer (key "raw") (.object e.pointer)
      e.world.heap.nodes.length (.normal (.object (e.pointer+1)),e.world.heap) := by
  have protect := frozen base p.body.parts (e.pointer+1)
  exact ⟨(ok.called.parameters (ready p)).1,protect.1,protect.2,property_observed ok.rawSlot⟩

end JsProof.Test262.TemplateFrozen
