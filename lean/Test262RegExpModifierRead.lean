import Test262RegExpUnicodeScan
import Test262RegExpModifierRun
import Test262RegExpInvalidRead

/-! Each var is fresh. Assertions may only refer to the immediately
preceding binding, with no rebinding of RegExp or assertion helpers.
Bare literal and new expressions must also parse and be evaluated. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifier
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)
open RegExpWord.Parser (fresh)

def raw : Reader Source
  | .word "new" :: ts => do
    let (x,xs) ← RegExpInvalid.Parser.input (.word "new" :: ts)
    return (⟨x,true⟩,xs)
  | .word pat :: xs => do return (⟨← spelling pat,false⟩,xs)
  | _ => none

def source (ts : Tokens) : Option (Source × Tokens) := do
  let (s,xs) ← raw ts
  guard (compile s.x).isSome
  return (s,xs)

def test (positive : Bool) : Reader Query
  | .word "test" :: .lp :: .text s :: .rp :: tail => some (.test s positive,tail)
  | .word field :: tail => do
    let f ← Objects.RegExpFlags.order.find? (fun f => f.spelling == field)
    return (.property f positive,tail)
  | _ => none

def assertion (bound : String) (ts : Tokens) : Option (Query × Tokens) := do
  let (yes,ts) := match ts with
    | .bang :: tail => (false,tail)
    | _ => (true,ts)
  let .word name :: .dot :: tail := ts | none
  guard (name = bound)
  let (q,tail) ← test yes tail
  return (q,← close none tail)

def queries (name : String) : Nat → Reader (List Query)
  | k+1,.word "assert" :: .lp :: ts => do
    let (q,ts) ← assertion name ts
    let (qs,tail) ← queries name k ts
    return (q :: qs,tail)
  | _,ts => some ([],ts)

def blocks {α β : Type} (reader : Reader α) (make : α → List Query → β) :
    Nat → List String → Tokens → Option (List β)
  | _,_,[] => some []
  | 0,_,_ => none
  | k+1,used,.word "var" :: .word name :: .gt :: ts => do
    guard (fresh ("RegExp" :: used) name)
    let (s,.semi :: ts) ← reader ts | none
    let (qs,tail) ← queries name ts.length ts
    guard (!qs.isEmpty)
    return make s qs :: (← blocks reader make k (name :: used) tail)
  | k+1,used,ts => do
    let (s,.semi :: tail) ← reader ts | none
    return make s [] :: (← blocks reader make k used tail)

def readWith {α β : Type} (reader : Reader α) (make : α → List Query → β)
    (ts : Lex.Tokens) : Option (List β) := do
  guard (!ts.isEmpty)
  blocks reader make ts.length [] (ts.map Lex.Token.kind)

end Parser

def parse := Parser.readWith Parser.source Case.mk
end JsProof.Test262.RegExpModifier
