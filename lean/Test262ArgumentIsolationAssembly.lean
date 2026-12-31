import Test262ArgumentIsolationSegments

/-! Connect the full original Script to the ordered eval inputs, independently of the source partition proposed by the host. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open SmScanner (Piece Scanned)
open RegExpNameParts (join Spells)

theorem certify (src header body : String) (intro : Piece) (ps : List Piece)
    (ds : Program) (ss : List Summary) (log : List Text)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (binding : Spells ((intro::ps).map Piece.text) body) (start : Introduction intro)
    (sections : Sections ps ds ss) (freshness : distinct ss = true)
    (trace : live ss = log) : Certified false (script false src) log := by
  have lex := exact_source (sound_next start.source sections.source) binding
  exact ⟨rfl,intro.tokens,tokenList ps,ds,ss,lexedWith lexAll bind comment lex false,
    start.syntaxOK,sections.consumed,nonempty sections,sections.executed,freshness,trace⟩

theorem verified_file {effective log} (ok : Certified false effective log) :
    ∃ intro tokens ds,
      LexedWith lexAll false effective (intro ++ tokens) ∧
      take introTokens intro = some [] ∧ ReadGroups tokens ds ∧ ds ≠ [] ∧ Verified ds := by
  obtain ⟨_,intro,ts,ds,ss,lex,start,consumed,has,exec,different,_⟩ := ok
  exact ⟨intro,ts,ds,lex,start,consumed,has,ss,exec,different⟩

end JsProof.Test262.ArgumentIsolation
