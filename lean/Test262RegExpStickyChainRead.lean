import Test262RegExpStickyChainRun

/-! Closed literal or constructor programs with disjoint bindings.
Each replacement is checked before the next cursor observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpStickyChain
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpLiveCursor (Placed place placed result)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpTemplate (site)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal)
open RegExpStrictReset (safe)
abbrev lexAll := RegExpArrowScan.lexAll

def plain (s : Text) := !s.isEmpty && s.length ≤ 32 && s.all (fun c =>
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122))

def cursor : Reader Cursor
  | .sign true :: .decimal n :: ts =>
    if n ≤ 9007199254740991 then some (.integer true n,ts) else none
  | .decimal n :: ts =>
    if n ≤ 9007199254740991 then some (.integer false n,ts) else none
  | .text s :: ts => some (.stringValue s,ts)
  | .lc :: .rc :: ts => some (.object,ts)
  | _ => none

def assertion : Reader Unit
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => some ((),ts)
  | _ => none

def observed (name : String) (ts : Tokens) : Option (Command × Tokens) := do
  let ((),.word n :: .dot :: .word "lastIndex" :: .comma :: .decimal k :: .rp :: .semi :: tail)
    ← assertion ts | none
  guard (n = name ∧ k ≤ 9007199254740991)
  return (.last k,tail)

def call (name : String) : Reader Text
  | .dot :: .word "replace" :: .lp :: .word n :: .comma :: .text r :: .rp :: ts => do
    guard (n = name)
    return (r,ts)
  | _ => none

def literal (name : String) : Nat → Reader (List Command)
  | 0,_ => none
  | _ + 1,[] => some ([],[])
  | fuel + 1,.word n :: .dot :: .word "lastIndex" :: .gt :: ts => do
    guard (n = name)
    let (v,.semi :: ts) ← cursor ts | none
    let ((),.text s :: ts) ← assertion ts | none
    let (r,.comma :: .text expected :: .rp :: .semi :: ts) ← call name ts | none
    let (cs,tail) ← literal name fuel ts
    return (.write v :: .literal s r expected :: cs,tail)
  | _,_ => none

def assigns (name input dest : String) (s : Text) : Nat → Reader (List Command)
  | 0,_ => none
  | _ + 1,[] => some ([],[])
  | fuel + 1,.word d :: .gt :: .word i :: ts => do
    guard (d = dest ∧ i = input)
    let (r,.semi :: ts) ← call name ts | none
    let ((),.word a :: .comma :: .text expected :: .rp :: .semi :: ts) ← assertion ts | none
    guard (a = dest)
    let (last,ts) ← observed name ts
    let (cs,tail) ← assigns name input dest s fuel ts
    return (.assign input dest s r expected :: last :: cs,tail)
  | _,_ => none

def variables (input : String) (s : Text) (ts : Tokens) : Option Program := do
  let .word "var" :: .word n :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
    .text p :: .comma :: .text fs :: .rp :: .semi :: ts := ts | none
  guard (plain p && fs == [121] && safe [input] n)
  let .word target :: .dot :: .word "test" :: .lp :: .word arg :: .rp :: .semi :: ts := ts | none
  guard (target = n ∧ arg = input)
  let (last,.word "var" :: .word d :: ts) ← observed n ts | none
  guard (safe [input,n] d)
  let (cs,[]) ← assigns n input d s 11 (.word d :: ts) | none
  return ⟨⟨n,some (input,s,d)⟩,p,.test input s :: last :: cs⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: .word n :: .gt :: ts := ts.map Lex.Token.kind | none
  guard (safe [] n)
  match ts with
  | .word raw :: .semi :: ts =>
    let q ← RegExpModifier.spelling raw
    guard (plain q.pattern && q.code == [121])
    let (cs,[]) ← literal n 11 ts | none
    guard (!cs.isEmpty)
    return ⟨⟨n,none⟩,q.pattern,cs⟩
  | .text s :: .semi :: ts => variables n s ts
  | _ => none

end JsProof.Test262.RegExpStickyChain
