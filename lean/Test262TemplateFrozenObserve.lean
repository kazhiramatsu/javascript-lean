import Test262TemplateFrozenRun

/-!
The two completed assignment paths have different outcomes, and each keeps the heap used by the next observation. TypeError in a strict callback is the expected thrown completion.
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

def WriteReturns (h : Store) (i : ObjectId) (strict : Bool) :=
  assignTo FunctionNew.deny strict h i prop value h.nodes.length =
    some (if strict then (.typeError,h) else (.normal value,h)) ∧
  Get FunctionNew.deny h i prop (.object i) h.nodes.length (.normal .undef,h)

theorem Missing.result {h : Store}
    (m : Missing h i prop h.nodes.length) (strict : Bool) : WriteReturns h i strict := by
  obtain ⟨sloppy,thrown,read⟩ := m.unchanged FunctionNew.deny value
  cases strict with
  | false => exact ⟨sloppy,read⟩
  | true => exact ⟨(strictResultAgrees ..).trans thrown,read⟩

theorem Run.attempts (ok : Run (.add strict s) g e t) :
    global t "templateObject" ≠ some (Objects.Value.primitive .null) ∧
    WriteReturns e.world.heap e.pointer strict ∧
    property e.world.heap (.object e.pointer) (key "raw") ≠ some Objects.Value.undef ∧
    WriteReturns e.world.heap (e.pointer+1) strict :=
  ⟨fun same => (nomatch ok.read.symm.trans same),
    ok.verified.1.result strict, fun same => (nomatch ok.rawSlot.symm.trans same),
    ok.verified.2.result strict⟩

theorem Run.sloppy (ok : Run (.add false s) g e t) :
    let h := e.world.heap
    assignTo FunctionNew.deny false h e.pointer prop value h.nodes.length =
      some (.normal value,h) ∧
    get FunctionNew.deny h e.pointer prop (.object e.pointer) h.nodes.length =
      some (.normal .undef,h) ∧
    assignTo FunctionNew.deny false h (e.pointer+1) prop value h.nodes.length =
      some (.normal value,h) ∧
    get FunctionNew.deny h (e.pointer+1) prop (.object (e.pointer+1)) h.nodes.length =
      some (.normal .undef,h) := by
  obtain ⟨_,⟨one,read⟩,_,⟨two,other⟩⟩ := ok.attempts
  exact ⟨one,get_iff.mp read,two,get_iff.mp other⟩

theorem Run.strict (ok : Run (.add true s) g e t) :
    let h := e.world.heap
    strictSet FunctionNew.deny h e.pointer prop value (.object e.pointer) h.nodes.length =
      some (.typeError,h) ∧
    strictSet FunctionNew.deny h (e.pointer+1) prop value (.object (e.pointer+1)) h.nodes.length =
      some (.typeError,h) := by
  obtain ⟨_,⟨one,_⟩,_,⟨two,_⟩⟩ := ok.attempts
  exact ⟨(strictResultAgrees ..).symm.trans one,(strictResultAgrees ..).symm.trans two⟩

theorem Run.checked (ok : Run (.check x y n probes) g e t) :
    Live e.world.heap base e.pointer [x,y] ∧
    (∀ q ∈ probes, Probe.Verified e.world.heap e.pointer q) :=
  ⟨ok.arrays.1,ok.verified⟩

end JsProof.Test262.TemplateFrozen
