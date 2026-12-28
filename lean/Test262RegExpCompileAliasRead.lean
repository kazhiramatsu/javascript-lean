import Test262RegExpCompileAliasTerms

/-! Declaration lists may mix initialized and uninitialized names.
Reject duplicates and shadowing. Lower each initializer in place
while hoisting only the var names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpCompileAlias
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpRecompile.Parser (legal)

def initializer (names : List String) (k : String) : Reader (List Statement)
  | .gt :: xs => do
    let (x,tail) ← expression names xs
    return ([.assign k x],tail)
  | ts => some ([],ts)

def declarations : Nat → List String → Reader (List String × List Statement)
  | n+1,old,.word k :: ts => do
    guard (legal k && !old.contains k)
    let names := old ++ [k]
    let (first,tail) ← initializer names k ts
    match tail with
    | .semi :: xs => some ((names,first),xs)
    | .comma :: xs => do
      let ((more,items),rest) ← declarations n names xs
      return ((more,first ++ items),rest)
    | _ => none
  | _,_,_ => none

def body : Nat → List String → Tokens → Option Program
  | _,names,[] => some ⟨names,[]⟩
  | n+1,names,.word "var" :: xs => do
    let ((decl,first),rest) ← declarations (n+1) names xs
    let p ← body n decl rest
    return {p with body := first ++ p.body}
  | n+1,names,ts => do
    let (cmd,tail) ← statement names ts
    let p ← body n names tail
    return {p with body := cmd :: p.body}
  | 0,_,_ => none

def hasCall : Statement → Bool
  | .assign _ (.call ..) | .same (.call ..) _ | .evaluate (.call ..) => true
  | _ => false

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.body ts.length [] (ts.map Lex.Token.kind)
  guard (p.body.any Parser.hasCall)
  return p

end JsProof.Test262.RegExpCompileAlias
