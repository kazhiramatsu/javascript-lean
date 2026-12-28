import Test262RegExpCompilePropertiesRun

/-! Each descriptor has exactly one ordinary function. It can
increment a declared observer if called. The verification quantifies
over arbitrary getter effects, so it does not assume these bodies
return a particular value or leave their counters unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpCompileProperties.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpRecompile.Parser (legal literal)
open RegExpSetSite (Literal)

def fresh (seen : List String) (name : String) :=
  legal name && !seen.contains name

def receiver (used : List String) : Reader (String × Literal)
  | .word "var" :: .word k :: .gt :: .word pattern :: .semi :: ts => do
    guard (fresh used k)
    return ((k,← literal pattern),ts)
  | _ => none

def counters (used : List String) : Nat → List String → Reader (List String)
  | n+1,rev,.word "var" :: .word k :: .gt :: .decimal 0 :: .semi :: tail => do
    guard (fresh (rev ++ used) k)
    counters used n (k :: rev) tail
  | _,rev,ts => some (rev.reverse,ts)

def entry (vars used : List String) : Reader Entry
  | .word k :: .colon :: .lc :: .word "get" :: .colon :: .word "function" ::
      .lp :: .rp :: .lc :: .word name :: .word "+=" :: .decimal 1 :: .semi ::
      .rc :: .rc :: xs => do
    guard (k = "flags" ∨ k = "source" ∨
      Objects.RegExpFlags.order.any (fun f => decide (f.spelling = k)))
    guard (vars.contains name && !used.contains k)
    return (⟨k,name⟩,xs)
  | _ => none

def entries (vars : List String) : Nat → List String → Reader (List Entry)
  | 0,_,_ => none
  | n+1,used,ts => do
    let (x,more) ← entry vars used ts
    match more with
    | .rc :: .semi :: rest => some ([x],rest)
    | .comma :: xs => do
      let (tail,rest) ← entries vars n (x.field :: used) xs
      return (x :: tail,rest)
    | _ => none

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let ((a,x),tail) ← receiver [] ts
  let ((b,y),tail) ← receiver [a] tail
  let (vars,.word "var" :: .word name :: .gt :: .lc :: rest) ←
    counters [a,b] tail.length [] tail | none
  guard (fresh (a :: b :: vars) name)
  let (es,more) ← entries vars rest.length [] rest
  return (⟨a,x,b,y,vars,name,es⟩,more)

end JsProof.Test262.RegExpCompileProperties.Parser
