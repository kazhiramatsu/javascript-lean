import Test262TemplateCacheExecute

/-!
The expected identity comes from the assertion. The actual identity
comes from a registry lookup. A successful run entails agreement of
these two independent observations and both arrays remain live.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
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
open Invoke (Code Env Arg closure allocated invoke Called invoke_iff)

namespace Trial
def context (r : Trial) : Compilation.Context :=
  ⟨r.start.tag,r.middle,r.first.call.world⟩
end Trial

structure Observed (strict : Bool) (p : Program) (r : Trial) : Prop where
  ran : Reached p r
  code : Compilation.Recompiled strict p.body p.later r.context r.compiledBody r.second
  between : global r.middle "firstObject" = some (.object r.first.call.pointer) ∧
    global r.middle "previousObject" = some nullValue
  final : global r.second.after "firstObject" = some (.object r.first.call.pointer) ∧
    global r.second.after "previousObject" = some (.object r.second.call.pointer)
  arrays : Live r.second.call.world.heap base r.first.call.pointer p.body.parts ∧
    Live r.second.call.world.heap base r.second.call.pointer r.compiledBody.parts
  equal : r.first.call.pointer = r.second.call.pointer ↔ original = p.later.location
  rawEqual : r.first.call.pointer+1 = r.second.call.pointer+1 ↔ original = p.later.location
  disjoint : original ≠ p.later.location → Apart r.first.call.pointer r.second.call.pointer
  asserted : p.expectSame = true ↔ p.later.reused = true

theorem Reached.observed (ok : Reached p r) (strict : Bool) : Observed strict p r := by
  have start := r.start.coherent p.caller
  have a := ok.first.invoked.issued
  have b := ok.second.invoked.issued
  have ready := (advance a).coherent start
  have slots := compared ok.checked ok.second.reads
  obtain ⟨same,raw,diff,kept⟩ := identity start a (p.advance _) b
  exact ⟨ok,Compilation.recompiles strict r.context ok.source ready ok.second,
    TemplateCache.saved ok.saved ok.first.reads,⟨slots.1,ok.second.reads⟩,
    kept,same,raw,diff,slots.2.trans (same.trans (same_node _))⟩

theorem closures_differ (ok : Reached p r) (factory : p.caller = .factory)
    (again : p.later = .same) :
    (closure ⟨r.start.heap,[]⟩ "" 0).1 ≠ (closure r.first.call.world "" 0).1 ∧
    r.first.call.pointer = r.second.call.pointer := by
  let initial : State := ⟨r.start.heap,[]⟩
  have fresh := (allocated r.first.call.world "" 0).2.1
  have one := ok.first.invoked.issued
  rw [factory] at one
  have present := one.preserves (allocated initial "" 0).2.2
  refine ⟨?_,(ok.observed false).equal.mpr (by rw [again];rfl)⟩
  intro eq
  change (closure initial "" 0).1 = _ at eq
  rw [eq,fresh] at present; cases present

def check (p : Program) := (execute p).isSome

def Effects (strict : Bool) (p : Program) := ∃ r, Observed strict p r

theorem check_iff (strict : Bool) : check p = true ↔ Effects strict p := by
  constructor
  · intro ok
    cases hit : execute p with
    | none => rw [check,hit] at ok; cases ok
    | some r => exact ⟨r,(execute_iff.mp hit).observed strict⟩
  · rintro ⟨_,ok⟩
    rw [check,execute_iff.mpr ok.ran]; rfl

theorem declared_result (ok : check p = true) : p.expectSame = true ↔ p.later.reused = true := by
  obtain ⟨_,facts⟩ := (check_iff false).mp ok
  exact facts.asserted

end JsProof.Test262.TemplateCache
