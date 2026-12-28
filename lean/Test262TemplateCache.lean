import Test262TemplateCacheRead

/-!
Static and code-generating Scripts have different entry points and
permissions. Strictness is supplied by the enclosing Script.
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

def Pass (dynamic strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse dynamic ts = some p ∧ Effects strict p

theorem pass_both {dynamic : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse dynamic ts = some p)
    (ok : check p = true) (strict : Bool) : Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay {dynamic strict src} (ok : Pass dynamic strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse dynamic ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff strict).mpr ok⟩

theorem Pass.source {dynamic strict src} (ok : Pass dynamic strict src) :
    ∃ header body ts p r, src = script strict (header ++ body) ∧ headerOK header = true ∧
      Scanner.Scanned [] false (bytes body) ts ∧ Read.script ts = some (p,[]) ∧
      p.later.dynamic = dynamic ∧ Observed strict p r := by
  obtain ⟨ts,p,⟨header,body,text,clean,tokens⟩,parsed,_,observed⟩ := ok
  exact ⟨_,_,_,_,_,text,clean,scanned tokens,(parse_iff.mp parsed).1,(parse_iff.mp parsed).2,observed⟩

theorem Pass.static_only (ok : Pass false strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧
      (p.later = .same ∨ ∃ code, p.later = .another code) ∧ Effects strict p := by
  obtain ⟨ts,p,tokens,parsed,done⟩ := ok
  obtain ⟨read,closed⟩ := parse_iff.mp parsed
  refine ⟨_,_,tokens,read,?_,done⟩
  cases hit : p.later with
  | same => exact .inl rfl
  | another code => exact .inr ⟨_,rfl⟩
  | _ => rw [hit] at closed; cases closed

end JsProof.Test262.TemplateCache
