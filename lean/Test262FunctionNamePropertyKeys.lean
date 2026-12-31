import Test262FunctionNamePropertyRender

/-! The well-known iterator symbol is already present. The following
three Symbol calls allocate distinct identities, including the empty
description and the absent one. The latter names are observably different. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

inductive Name where
  | prop | literal | empty | five | point | iterator | foo | hollow | unseen | pattern
  deriving DecidableEq, Repr, Lean.ToExpr

def wellKnown : FunctionMetadata.State :=
  let (i,s) := FunctionMetadata.blank.symbol (some (FunctionMetadata.ascii "Symbol.iterator"))
  s.put "Symbol.iterator" false i

def freshSymbol (s : FunctionMetadata.State) (n : String) (d : Option Text) :=
  let (i,t) := s.symbol d
  t.put n true i

def symbols :=
  let x := freshSymbol wellKnown "fooSymbol" (some [102,111,111])
  let y := freshSymbol x "emptySymbol" (some [])
  freshSymbol y "undefSymbol" none

def Name.label (r : Render) : Name → Label
  | .prop => .text (FunctionMetadata.ascii "prop")
  | .literal => .text (FunctionMetadata.ascii "literal")
  | .empty => .text []
  | .five => .text [53]
  | .point => .text [48,46,52]
  | .iterator => .computed "Symbol.iterator"
  | .foo => .computed "fooSymbol"
  | .hollow => .computed "emptySymbol"
  | .unseen => .computed "undefSymbol"
  | .pattern => .text (rendered r)

def Name.resolved (r : Render) : Name → Resolved
  | .prop => ⟨key "prop",FunctionMetadata.ascii "prop"⟩
  | .literal => ⟨key "literal",FunctionMetadata.ascii "literal"⟩
  | .empty => ⟨.string [],[]⟩
  | .five => ⟨.string [53],[53]⟩
  | .point => ⟨.string [48,46,52],[48,46,52]⟩
  | .iterator => ⟨.symbol 0,FunctionMetadata.ascii "[Symbol.iterator]"⟩
  | .foo => ⟨.symbol 1,FunctionMetadata.ascii "[foo]"⟩
  | .hollow => ⟨.symbol 2,[91,93]⟩
  | .unseen => ⟨.symbol 3,[]⟩
  | .pattern => ⟨.string (rendered r),rendered r⟩

def Name.display (r : Render) (k : Name) := (k.resolved r).display
def Name.keyAt (r : Render) (k : Name) := (k.resolved r).key

theorem resolves (r : Render) (k : Name) :
    (k.label r).resolve symbols = some (k.resolved r) := by cases k <;> rfl

theorem different (r : Render) {k j : Name} (ne : k ≠ j) : k.keyAt r ≠ j.keyAt r := by
  cases k <;> cases j <;> first | exact False.elim (ne rfl)
                                | exact fun eq => nomatch eq

theorem name_alias (r : Render) :
    Name.empty.display r = Name.unseen.display r ∧ Name.empty.keyAt r ≠ Name.unseen.keyAt r :=
  ⟨rfl,different r (by decide)⟩

end JsProof.Test262.FunctionNameProperty
