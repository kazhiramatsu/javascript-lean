import JModelPipeline
import FlowClassComputedFile
import Test262ComputedAsync

/-!
A function key preserves its actual source spelling. The same machine that
prepared the computed members executes the getter, setter and method probes.
Splitting at an assertion exposes the state after every earlier observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComputedLiteral
open Test262 Test262.Classes
open WithComputed (SourceFunction referenceKey)
open ComputedFlow (machine Success Evaluates)

variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {caller : Bool} {src : String}

theorem file : ComputedAsync.Pass caller src ↔
    Accepted sys s ComputedAsync.lex ComputedAsync.parse caller src Success := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,k,done⟩ => ⟨ts,p,h,k,ComputedFlow.success_iff.mpr done⟩,
    fun ⟨ts,p,h,k,done⟩ => ⟨ts,p,h,k,ComputedFlow.success_iff.mp done⟩⟩

theorem separate {f g : SourceFunction} {a b key key'}
    (different : f.spelling ≠ g.spelling)
    (left : referenceKey (.text f.spelling) a = some key)
    (right : referenceKey (.text g.spelling) b = some key') :
    key ≠ key' := by
  rintro rfl
  exact different (ComputedAsync.spelling_unique left right)

theorem inspect (h : Accepted sys s ComputedAsync.lex ComputedAsync.parse caller src Success) :
    ∃ header body ts p first final,
      src = script caller (header ++ body) ∧ headerOK header = true ∧
      ComputedAsync.Scanned false (bytes body) ts ∧ WithComputed.parse ts = some p ∧
      ComputedAsync.projected p = some (ComputedAsync.names ts) ∧ ComputedAsync.names ts ≠ [] ∧
      (∀ f ∈ ComputedAsync.names ts, ∃ input chars rest,
        input = chars ++ rest ∧
        WithComputed.FunctionSource.take ComputedAsync.parts input = some (chars,rest) ∧
        f.spelling = chars.map Char.toNat ∧
        AsyncSourceText.stringify (.literal f.spelling) = some (chars.map Char.toNat)) ∧
      Flow.Runs machine (ComputedFlow.prepare p) (ComputedFlow.initial p.global) () first ∧
      Evaluates first p.statements final ∧
      ∀ xs a ys, p.statements = xs ++ a :: ys →
        ∃ before after, Evaluates first xs before ∧
          Flow.Runs machine (ComputedFlow.sample a) before a.expected.datum after ∧
          Evaluates after ys final := by
  obtain ⟨ts,p,⟨header,body,bind,good,lex⟩,read,t,exec⟩ := accepted_iff.mp h
  obtain ⟨base,keys,nonempty⟩ := ComputedAsync.parse_iff.mp read
  obtain ⟨mid,start,run⟩ := ComputedFlow.execution_iff.mp exec
  have scanned := ComputedAsync.source lex
  refine ⟨header,body,ts,p,mid,t,bind,good,scanned,base,keys,nonempty,
    fun _ mem => ComputedAsync.seen scanned mem,ComputedFlow.prepare_iff.mpr start,
    ComputedFlow.evaluates_iff.mpr run,?_⟩
  intro xs a ys split
  rw [split] at run
  obtain ⟨before,after,prefixDone,result,suffixDone⟩ := run.at_assertion
  exact ⟨before,after,ComputedFlow.evaluates_iff.mpr prefixDone,
    ComputedFlow.sample_iff.mpr result,ComputedFlow.evaluates_iff.mpr suffixDone⟩

end JsProof.JSCert.Registered.ComputedLiteral
