import Test262StringReplaceStaticsRun
import Test262RegExpScan

/-! Fixed bindings prevent shadowing. Each key of the literal is tied
to its long form on the constructor. A statement following a function
expression needs a separator or an actual intervening line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceStatics
open Objects
open Values (Text Number)
open Strings (allowed allowed_iff)
open RegExpLegacySnapshot (saved Preserved preserved)
open RegExpLegacyAccess (Convert World)
open Strings.Functional (Job)
open Strings.Replacement (positions)
open TypedArrayBrands (Tokens Reader)
open RegExpLegacySnapshot (Column columns)

def safe : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | ⟨.rc,_,_⟩ :: ⟨.word "var",_,false⟩ :: _ => false
  | _ :: tail => safe tail

def field (c : Column) : Tokens → Option Tokens
  | .text label :: .colon :: .word "RegExp" :: .dot :: .word name :: ts =>
    if c.label true = label ∧ c.label false = Assignments.ascii name then some ts else none
  | _ => none

def members : List Column → Tokens → Option Tokens
  | [],.rc :: .semi :: ts => some ts
  | c :: cs,.comma :: ts => do members cs (← field c ts)
  | _,_ => none

/- Require a nonempty ASCII letter word, or one repeated disjunction
whose branches all consume a code unit. This avoids legacy escapes
and nullable backtracking semantics at the initial match. -/
def letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def pattern (raw : String) : Bool :=
  match bytes raw with
  | ['/','(',x,'|','(',y,')','|',z,')','+','/'] => letter x && letter y && letter z
  | '/' :: x :: cs => letter x && ends cs
  | _ => false
where
  ends : List Char → Bool
    | ['/'] => true
    | [] => false
    | c :: tail => letter c && ends tail

def seed : Reader Seed
  | .word raw :: .dot :: .word "exec" :: .lp :: .text s :: .rp :: .semi ::
      .word "var" :: .word "before" :: .gt :: .lc :: ts => do
    guard (pattern raw)
    let head :: rest := columns | none
    return (⟨raw,s⟩,← members rest (← field head ts))
  | _ => none

def inputs : Reader (Text × Text)
  | .word "var" :: .word "text" :: .gt :: .text s :: .semi ::
    .word "var" :: .word "searchValue" :: .gt :: .text q :: .semi ::
    .word "var" :: .word "replaceValue" :: .semi :: ts => some ((s,q),ts)
  | _ => none

def parameters : Tokens → Option Tokens
  | .word "replaceValue" :: .gt :: .word "function" :: .lp ::
    .word "matchStr" :: .comma :: .word "matchStart" :: .comma :: .word "textStr" ::
    .rp :: .lc :: ts => some ts
  | _ => none

def reference (a b : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .comma ::
    .word y :: .rp :: .semi :: ts => if x = a ∧ y = b then some ts else none
  | _ => none

def index : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "matchStart" ::
    .comma :: .decimal n :: .rp :: .semi :: ts => some (n,ts)
  | _ => none

def conclusion : Reader Text
  | .word "return" :: .text s :: .semi :: .rc :: .semi :: .word "var" :: ts
  | .word "return" :: .text s :: .semi :: .rc :: .word "var" :: ts => some (s,ts)
  | _ => none

def assignment : Tokens → Option Tokens
  | .word "result" :: .gt :: .word "text" :: .dot :: .word "replace" ::
    .lp :: .word "searchValue" :: .comma :: .word "replaceValue" :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "result" :: .comma :: ts =>
    some ts
  | _ => none

def lambda (ts : Tokens) : Option (Action × Tokens) := do
  let ((s,q),ts) ← inputs ts
  let ts ← reference "matchStr" "searchValue" (← parameters ts)
  let (i,ts) ← index ts
  let (result,ts) ← conclusion (← reference "textStr" "text" ts)
  let .text expected :: .rp :: .semi :: tail ← assignment ts | none
  return (⟨s,q,i,result,expected⟩,tail)

end JsProof.Test262.StringReplaceStatics
