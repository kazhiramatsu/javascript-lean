import Test262TemplateDisplayRead

/-!
A diagnostic for implementation-permitted source displays, excluded
from ordinary passing counts and engine-disagreement totals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateDisplay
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
open Objects.RegExpDisplay (Render Original)
open ArrowTemplate (Equivalent equivalent_iff plain readSource Query initial first second)
open StringScripts (World)
open TemplateSteps

def Diagnostic (caller : Bool) (src : String) :=
  ∃ ts p h g, LexedWith lex caller src ts ∧ parse ts = some p ∧ Findings p h g

theorem diagnostic_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) := by
  obtain ⟨_,_,evidence⟩ := check_iff.mp ok
  exact ⟨_,_,_,_,lexedWith lex bind comment tokens strict,parsed,evidence⟩

theorem replay {caller src} (ok : Diagnostic caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,h,g,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,check_iff.mpr ⟨h,g,ok⟩⟩

theorem Diagnostic.counterexample {caller src} (ok : Diagnostic caller src) :
    ∃ ts p h g r, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      Admitted r ∧ Prepared p h g ∧
      execute p r = some (.mismatch (text r),committed h g (text r),second) ∧
      TemplateSteps.read (committed h g (text r)) "e" = some (actual (text r)) ∧
      ¬ Universal p := by
  obtain ⟨_,_,_,_,tokens,parsed,evidence⟩ := ok
  exact ⟨_,_,_,_,_,tokens,parse_iff.mp parsed,evidence.changedB.1,evidence.numbers,
    evidence.changedB.2,(assignment evidence.numbers _).2,evidence.notAll⟩

end JsProof.Test262.TemplateDisplay
