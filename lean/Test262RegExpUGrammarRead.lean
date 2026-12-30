import Test262RegExpUGrammarRun

/-! Accept a recognized violation or a supported well-formed source
inside assert.throws. The execution predicate alone decides whether
that throw is justified. Consume every normal and abrupt statement. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000
namespace JsProof.Test262.RegExpUGrammar
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open StringFlags (Realm)
open RegExpRawUnits (initial Ticket)
open RegExpPointReference (Row)
open RegExpDynamicChecks (checks Extends Expected)
open RegExpEarlyEscape (rejects Rejected rejected)

abbrev lexAll := RegExpTemplateBlocks.lexAll

def wellFormed (s : Text) : Bool :=
  (RegExpRawUnits.delimit s).any fun x =>
    (RegExpPointReference.compile x.pattern x.flags).isSome

def read (ts : Tokens) : Option (Entry × Tokens) := do
  match RegExpRangeEval.step ts with
  | some (s,t) =>
    guard (rejects s || wellFormed s)
    return (.fault s,t)
  | none =>
    let (q,t) ← RegExpPointReference.statement ts
    return (.observed q,t)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (e,t) ← read ts
    return e::(← rows n t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && RegExpArrowScan.permitted ts)
  rows 128 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpUGrammar
