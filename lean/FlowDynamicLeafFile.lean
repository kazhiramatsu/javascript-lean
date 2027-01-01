import FlowDynamicActiveGraph
import Test262DynamicLeaf

/-!
A literal request activates a linked empty module. A single namespace
value is delivered to the original capability, with no pending reactions
or notifications. The strict and sloppy clients share this interface.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicLeafComposition
open Modules (File)

open DynamicActive (Tasks resolved)
open DynamicActiveComposition (Entered Available Prepared Finishes)

structure Success (strict : Bool) (source dep : File) (p : DynamicActive.Program) (last : Tasks) : Prop where
  script : Entered strict source.source p
  graph : Available source dep
  request : ∃ text tail, p.expr = .literal text tail ∧ Modules.Parse.ascii text = some dep.name
  noOtherRequest : (p.snapshot strict).batch.requests.length = 1
  answer : Prepared (.file dep.name) (p.snapshot strict).batch.requests [resolved]
  delivered : Finishes p.expr [resolved] last
  namespaceValue : last.lookup 0 = some (.settled (.fulfilled (.object 0)))
  clean : last.unhandled = []

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ source dep p last, files = [source,dep] ∧ Success strict source dep p last

variable {strict : Bool} {files : List File}

theorem success_iff {source dep : File} {p : DynamicActive.Program} {last : Tasks} :
    Success strict source dep p last ↔ DynamicLeaf.Success strict source dep p last := by
  open DynamicActiveComposition in
    exact ⟨fun h => ⟨entered_iff.mp h.script,available_iff.mp h.graph,h.request,h.noOtherRequest,
      prepared_iff.mp h.answer,finishes_iff.mp h.delivered,h.namespaceValue,h.clean⟩,
      fun h => ⟨entered_iff.mpr h.script,available_iff.mpr h.graph,h.request,h.noOtherRequest,
      prepared_iff.mpr h.answer,finishes_iff.mpr h.delivered,h.namespaceValue,h.clean⟩⟩

theorem pass_iff : Pass strict files ↔ DynamicLeaf.Pass strict files :=
  ⟨fun ⟨_,_,_,_,eq,h⟩ => ⟨_,_,_,_,eq,success_iff.mp h⟩,
   fun ⟨_,_,_,_,eq,h⟩ => ⟨_,_,_,_,eq,success_iff.mpr h⟩⟩

theorem sound (h : DynamicLeaf.check strict files = true) : Pass strict files :=
  pass_iff.mpr (DynamicLeaf.sound h)

theorem both (h : DynamicLeaf.check true files = true) : ∀ strict, Pass strict files :=
  fun strict => pass_iff.mpr (DynamicLeaf.both h strict)

theorem Pass.effects (h : Pass strict files) :
    ∃ source dep p last, files = [source,dep] ∧ Success strict source dep p last ∧
      (p.snapshot strict).declarations.entered = [.evaluation p.expr] ∧
      (p.snapshot strict).batch.tasks.lookup 0 = some (.pending []) ∧
      last.lookup 0 = some (.settled (.fulfilled (.object 0))) ∧
      last.queue = [] ∧ last.unhandled = [] := by
  obtain ⟨source,dep,p,last,eq,ok⟩ := h
  refine ⟨source,dep,p,last,eq,ok,ok.script.enteredOnce,?_,ok.namespaceValue,
    ok.delivered.quiet,ok.clean⟩
  obtain ⟨text,tail,literal,_⟩ := ok.request
  change (DynamicActive.ready p.expr).tasks.lookup 0 = _
  rw [literal]
  rfl

end JsProof.Test262.DynamicLeafComposition
