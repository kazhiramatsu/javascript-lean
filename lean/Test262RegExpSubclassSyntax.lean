import Test262RegExpSubclassLoop
import Test262RegExpSubclassSlices

/-! The two script forms have exactly the same class. Require an
adjacent ellipsis for rest/spread and no LineTerminator after return
or throw. Only literal sample values are allowed, in dense arrays.
Templates must be the complete closed forms selected by each reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpSubclass.Syntax
open Values (Text)

abbrev Tokens := List Lex.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def kinds : Lex.Tokens → Option Tokens
  | [] => some []
  | ⟨.dot,p,_⟩ :: ⟨.dot,q,_⟩ :: ⟨.dot,r,_⟩ :: ts => do
    guard (q = p+1 ∧ r = p+2)
    return .word "..." :: (← kinds ts)
  | t :: ts => do
    guard (!(ArrayScan.restricted [t] && ts.head?.any Lex.Token.line))
    return t.kind :: (← kinds ts)

theorem ellipsis (p : Nat) (ts : Lex.Tokens) :
    kinds (⟨.dot,p,false⟩ :: ⟨.dot,p+2,false⟩ :: ⟨.dot,p+3,false⟩ :: ts) = none := by
  rw [kinds]
  have no : ¬ (p+2 = p+1 ∧ p+3 = p+2) := fun bad =>
    Nat.ne_of_gt (Nat.lt_succ_self (p+1)) bad.1
  simp only [guard,ite_eq_right no]
  rfl

def header : Tokens → Option Tokens
  | .word "let" :: .word "called" :: .gt :: .decimal 0 :: .semi ::
      .word "class" :: .word "RE" :: .word "extends" :: .word "RegExp" :: .lc ::
      .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb ::
      .lp :: .word "..." :: .word "args" :: .rp :: .lc :: xs => some xs
  | _ => none

def superCall : Tokens → Option Tokens
  | .word "const" :: .word "actual" :: .gt :: .word "super" ::
      .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb ::
      .lp :: .word "..." :: .word "args" :: .rp :: .semi ::
      .word "called" :: .word "+=" :: .decimal 1 :: .semi ::
      .word "return" :: .word "actual" :: .semi :: .rc :: xs => some xs
  | _ => none

def declaration (ts : Tokens) : Option (Text × Tokens) := do
  let .word "toString" :: .lp :: .rp :: .lc :: .word "throw" ::
      .text msg :: .semi :: .rc :: .rc :: tail ← superCall (← header ts) | none
  return (msg,tail)

def sample (fixed : Option Text) : Reader Row
  | .lb :: xs => do
    let (p,f,xs) ← match fixed,xs with
      | none,.lb :: .text p :: .comma :: .text f :: .rb :: xs => some (p,f,xs)
      | some f,.text p :: xs => some (p,f,xs)
      | _,_ => none
    let .comma :: .text a :: .comma :: .text b :: .comma :: .text e :: .rb :: tail := xs | none
    return (⟨p,f,a,b,e⟩,tail)
  | _ => none

def entries (fixed : Option Text) : Nat → Reader (List Row)
  | _,.rb :: .semi :: tail => some ([],tail)
  | n+1,ts => do
    let (r,rest) ← sample fixed ts
    match rest with
    | .comma :: xs => do
      let (rs,tail) ← entries fixed n xs
      return (r :: rs,tail)
    | .rb :: .semi :: tail => some ([r],tail)
    | _ => none
  | _,_ => none

def batch (name : String) (flag : Option Text) : Reader (List Row)
  | .word "const" :: .word got :: .gt :: .lb :: xs =>
    if got = name then entries flag 64 xs else none
  | _ => none

def reset : Tokens → Option Tokens
  | .word "called" :: .gt :: .decimal 0 :: .semi :: ts => some ts
  | _ => none

def loopEnd : Tokens → Option Tokens
  | .word "count" :: .word "+=" :: .decimal 1 :: .semi :: .rc :: ts => some ts
  | _ => none

def introLoop : Tokens → Option Tokens
  | .word "let" :: .word "count" :: .gt :: .decimal 0 :: .semi :: ts => some ts
  | _ => none

def message (expected : String) : Tokens → Option Tokens
  | .word "const" :: .word "message" :: .gt :: .word "`" :: .text chars :: .semi :: ts =>
    if ascii expected = chars then some ts else none
  | _ => none

end JsProof.Test262.RegExpSubclass.Syntax
