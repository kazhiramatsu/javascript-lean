import Test262RegExpWideRun
import Test262RegExpUnicodeScan

/-! Read an entire Script of declarations followed by corresponding
test calls. Expand string addition using the same Number constant
and reject unordered or partially parsed quantifier forms. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpWide
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open BigIntMethod.Parser (close)

def pieces : Nat → Reader (List Part)
  | k+1,.sign false :: .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: ts => do
    let (ps,t) ← pieces k ts
    return (.safe :: ps,t)
  | k+1,.sign false :: .text s :: ts => do
    let (ps,t) ← pieces k ts
    return (.string s :: ps,t)
  | _,ts => some ([],ts)

def arguments : Reader Args
  | .word "new" :: .word "RegExp" :: .lp :: .text base :: ts => do
    let (terms,tail) ← pieces ts.length ts
    match tail with
    | .rp :: t => return (⟨base,terms,none⟩,t)
    | .comma :: .text f :: .rp :: t => return (⟨base,terms,some f⟩,t)
    | _ => none
  | _ => none

def query (name : String) : Reader (Text × Bool)
  | .word "assert" :: .lp :: ts => do
    let (yes,ts) := match ts with
      | .bang :: t => (false,t)
      | _ => (true,ts)
    let .word n :: .dot :: .word "test" :: .lp :: .text s :: .rp :: tail := ts | none
    guard (n = name)
    return ((s,yes),← close none tail)
  | _ => none

def rows : Nat → List String → Tokens → Option Program
  | _,_,[] => some []
  | k+1,bound,.word "var" :: .word n :: .gt :: ts => do
    guard (Realm.scriptIdentifier n && !bound.contains n)
    let (a,.semi :: tail) ← arguments ts | none
    guard (compile a.input.pattern a.input.code).isSome
    let ((s,yes),rest) ← query n tail
    return ⟨n,a,s,yes⟩ :: (← rows k (n :: bound) rest)
  | _,_,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length [] (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpWide
