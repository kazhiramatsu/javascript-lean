import Test262TemplateTailRead

/-!
Strict Script and helper certificate. Completion is the IIFE's boolean true even though there is no explicit assertion in these tests. The result does not treat a host resource error as a JavaScript completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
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
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

/-- The helper count fixes the original Test262 instance only. The body
result follows from the theorem about every safe nonnegative input. -/
def Pass (aux src : String) :=
  Helper aux ∧ ∃ ts p, LexedWith lex true src ts ∧ parse ts = some p ∧
    ∀ ks, Execution p count ks

theorem pass {raw header body aux : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (harness : helper aux = some count) : Pass aux (script true raw) :=
  ⟨helper_iff.mp harness,ts,p,lexedWith lex bind comment tokens true,parsed,
    fun ks => arbitrary p ks (by decide)⟩

theorem replay {src aux} (ok : Pass aux src) :
    helper aux = some count ∧ ∃ ts p, LexedWith lex true src ts ∧ parse ts = some p := by
  obtain ⟨read,ts,p,seen,parsed,_⟩ := ok
  exact ⟨helper_iff.mpr read,ts,p,seen,parsed⟩

theorem Pass.result (ok : Pass aux src) (ks : Stack) :
    ∃ ts p, LexedWith lex true src ts ∧ parse ts = some p ∧
    execute p count ks (count+1) = some (GeneratorMeta.flag true,ks) ∧
    execute p count ks count = none ∧
    (∀ m z, Completes p (begin p ks count) m z →
      count = m ∧ finalState p ks count = z) := by
  obtain ⟨_,ts,p,seen,parsed,run⟩ := ok
  obtain ⟨yes,no⟩ := (run ks).starting
  exact ⟨ts,p,seen,parsed,yes,no,fun _ _ other => (run ks).trace.unique other⟩

theorem Pass.fixed (ok : Pass aux src) (origin : helper aux = some n) : n = count :=
  Option.some.inj (origin.symm.trans (helper_iff.mpr ok.1))

end JsProof.Test262.TemplateTail
