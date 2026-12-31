import Test262ArgumentIsolationCuts

/-! Each parser consumes all tokens in its own section. The introductory allocation is mandatory, followed by one or more complete declaration and assertion groups. The semantic check uses no expected eval trace. -/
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

structure Introduction (p : Piece) : Prop where
  source : OpenPart false p
  syntaxOK : take introTokens p.tokens = some []

structure Group (p : Piece) (d : Definition) (s : Summary) : Prop where
  syntaxOK : definition p.tokens = some (d,[])
  result : summarize d = some s

inductive Sections : List Piece → Program → List Summary → Prop
  | last {p d s} : EndPart p → Group p d s → Sections [p] [d] [s]
  | more {p d s ps ds ss} : OpenPart true p → Group p d s → Sections ps ds ss →
      Sections (p::ps) (d::ds) (s::ss)

theorem Sections.source {ps ds ss} (h : Sections ps ds ss) : Sound true ps := by
  induction h with
  | last p _ => exact sound_last p
  | more p _ _ next => exact sound_next p next

theorem Sections.executed {ps ds ss} (h : Sections ps ds ss) : Executed ds ss := by
  induction h with
  | last _ g => exact .more (summarized g.result) .done
  | more _ g _ next => exact .more (summarized g.result) next

inductive ReadGroups : Tokens → Program → Prop
  | done : ReadGroups [] []
  | next {ts d tail ds} : definition ts = some (d,[]) → ReadGroups tail ds →
      ReadGroups (ts ++ tail) (d::ds)

theorem Sections.consumed {ps ds ss} (h : Sections ps ds ss) : ReadGroups (tokenList ps) ds := by
  induction h with
  | last _ g => exact .next g.syntaxOK .done
  | more _ g _ next => exact .next g.syntaxOK next

def Certified (strict : Bool) (effective : String) (log : List Text) : Prop :=
  strict = false ∧ ∃ intro tokens ds ss,
    LexedWith lexAll strict effective (intro ++ tokens) ∧
    take introTokens intro = some [] ∧ ReadGroups tokens ds ∧ ds ≠ [] ∧
    Executed ds ss ∧ distinct ss = true ∧ live ss = log

theorem nonempty {ps ds ss} (h : Sections ps ds ss) : ds ≠ [] := by
  cases h <;> intro e <;> cases e

end JsProof.Test262.ArgumentIsolation
