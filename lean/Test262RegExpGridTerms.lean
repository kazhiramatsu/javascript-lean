import Test262RegExpGridRun
import Test262RegExpLegacyNamesRead

/-! A syntax check takes the available Script global bindings as
a parameter. Constructor patterns and literal patterns both compile
with no flags. Optional messages must be syntactically complete. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpGrid.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open RegExpLegacyNames.Parser (literal)

def receiver : Reader (Bool × Text)
  | .word "new" :: .word "RegExp" :: .lp :: .text source :: .rp :: xs => do
    guard ((RegExpLegacyNames.compile source []).isSome)
    return ((false,source),xs)
  | .word rx :: xs => do return ((true,← literal rx),xs)
  | _ => none

def term (names : List String) : Reader Term
  | .text head :: .sign false :: .word field :: .sign false :: .text tail :: xs => do
    guard (names.contains field)
    return (.add head field (some tail),xs)
  | .text head :: .sign false :: .word field :: xs => do
    guard (names.contains field)
    return (.add head field none,xs)
  | .text head :: xs => some (.fixed head,xs)
  | _ => none

def message (names : List String) : Reader (Option Term)
  | .comma :: xs => do
    let (e,.rp :: .semi :: tail) ← term names xs | none
    return (some e,tail)
  | .rp :: .semi :: xs => some (none,xs)
  | _ => none

def row (names : List String) (ts : Tokens) : Option (Call × Tokens) := do
  let (truth,ts) := match ts with
    | .bang :: xs => (false,xs)
    | _ => (true,ts)
  let ((lit,rx),.dot :: .word "test" :: .lp :: ts) ← receiver ts | none
  let (arg,.rp :: ts) ← term names ts | none
  let (msg,tail) ← message names ts
  return (⟨lit,rx,arg,msg,truth⟩,tail)

def sequence (names : List String) : Nat → Reader (List Call)
  | k+1,.word "assert" :: .lp :: xs => do
    let (r,ts) ← row names xs
    let (rs,tail) ← sequence names k ts
    return (r::rs,tail)
  | _,ts => some ([],ts)

def entries : Nat → Reader (List Pair)
  | _,.rb :: tail => some ([],tail)
  | k+1,.lb :: .text a :: .comma :: .text b :: .rb :: xs => do
    match xs with
    | .rb :: tail => return ([(a,b)],tail)
    | .comma :: ts =>
      let (ps,tail) ← entries k ts
      return ((a,b) :: ps,tail)
    | _ => none
  | _,_ => none

end JsProof.Test262.RegExpGrid.Parser
