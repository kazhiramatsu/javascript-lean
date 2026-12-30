import Test262RegExpExecMatrixLoop
import Test262RegExpGuardScan

/-! Three for-of loops consume exactly the same unmodified table.
Each binding pattern is restricted to own data properties. The copy,
conditional getter order, throw thunk and callback return are parsed
independently of all asserted observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecMatrix
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (lockWith LockedWith lockedWith)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpClosures (localVar write read_back)
open RegExpCopy (Request Pair copied Cloned cloned)
open RegExpStrictReset (initial kind paths)
open RegExpCursor (Method)
open RegExpFlags (Flag)
open RegExpTemplate (text)

abbrev lexAll := RegExpGuardScan.lexAll

def signed : Reader Signed
  | .sign true :: .decimal n :: ts =>
    if n ≤ 9007199254740991 then some (⟨true,n⟩,ts) else none
  | .decimal n :: ts =>
    if n ≤ 9007199254740991 then some (⟨false,n⟩,ts) else none
  | _ => none

def bit (s : String) :=
  if s = "true" then some true else if s = "false" then some false else none

def row : Reader Row
  | .lc :: .word "regExp" :: .colon :: .word raw :: .comma ::
    .word "lastIndex" :: .colon :: ts => do
    let p ← RegExpModifier.spelling raw
    let [c] := p.pattern | none
    guard (RegExpCell.plain c && (p.code == [] || p.code == [103] || p.code == [121] ||
      p.code == [103,121] || p.code == [121,103]))
    let (cursor,.comma :: .word "input" :: .colon :: .text s :: .comma ::
      .word "result" :: .colon :: ts) ← signed ts | none
    let (result,.rc :: ts) ← signed ts | none
    return (⟨⟨p,false⟩,cursor,s,result⟩,ts)
  | _ => none

def rows : Nat → Reader (List Row)
  | _, .rb :: .semi :: ts => some ([],ts)
  | 0, _ => none
  | fuel + 1, ts => do
    let (r,tail) ← row ts
    match tail with
    | .comma :: rest =>
      let (rs,ts) ← rows fuel rest
      return (r :: rs,ts)
    | .rb :: .semi :: rest => return ([r],rest)
    | _ => none

def distinct (bound : List String) :=
  RegExpStrictReset.safe (["regExp","lastIndex","input","result"] ++ bound)

def header (table : String) (basic : Bool) : Reader String
  | .word "for" :: .lp :: .word "let" :: .lc :: .word "regExp" :: .comma ::
    .word "lastIndex" :: .comma :: .word "input" :: ts => do
    let ts ← if basic then
      match ts with
      | .comma :: .word "result" :: rest => some rest
      | _ => none
    else some ts
    let .rc :: .word "of" :: .word a :: .rp :: .lc :: .word "let" :: .word r :: .gt ::
      .word "new" :: .word "RegExp" :: .lp :: .word "regExp" :: .rp :: .semi :: ts := ts | none
    guard (a == table && distinct [table] r)
    return (r,ts)
  | _ => none

def callExpr (r : String) : Reader Unit
  | .word n :: .dot :: .word "exec" :: .lp :: .word "input" :: .rp :: ts => do
    guard (n = r)
    return ((),ts)
  | _ => none

def condition (r : String) : Reader Unit
  | .word "if" :: .lp :: .word a :: .dot :: .word "global" :: .word "||" ::
    .word b :: .dot :: .word "sticky" :: .rp :: .lc :: ts => do
    guard (a = r ∧ b = r)
    let .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
      .comma :: .lp :: .rp :: .word "=>" :: ts := ts | none
    let ((),.rp :: .semi :: .rc :: .word "else" :: .lc :: ts) ← callExpr r ts | none
    let ((),.semi :: .rc :: rest) ← callExpr r ts | none
    return ((),rest)
  | _ => none

def last (r : String) : Reader Unit
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .dot ::
    .word "lastIndex" :: .comma :: ts => do
    guard (name = r)
    return ((),ts)
  | _ => none

def basicLoop (table : String) (ts : Tokens) : Option Tokens := do
  let (r,.word n :: .dot :: .word "lastIndex" :: .gt :: .word "lastIndex" :: .semi :: ts) ←
    header table true ts | none
  guard (n = r)
  let ((),.semi :: ts) ← callExpr r ts | none
  let ((),.word "result" :: .rp :: .semi :: .rc :: ts) ← last r ts | none
  return ts

def property (r : String) : Reader Unit
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word name :: .comma ::
    .text k :: .comma :: .lc :: .word "value" :: .colon :: ts => do
    guard (name = r ∧ Key.string k = lastKey)
    return ((),ts)
  | _ => none

def lockEnd : Reader Unit
  | .comma :: .word "writable" :: .colon :: .word "false" :: .rc :: .rp :: .semi :: ts =>
    some ((),ts)
  | _ => none

def fixedLoop (table : String) (ts : Tokens) : Option Tokens := do
  let (r,ts) ← header table false ts
  let ((),.word "lastIndex" :: ts) ← property r ts | none
  let ((),ts) ← lockEnd ts
  let ((),ts) ← condition r ts
  let ((),.word "lastIndex" :: .rp :: .semi :: .rc :: ts) ← last r ts | none
  return ts

def same (name : String) : Reader Bool
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word n :: .comma :: .word b ::
    .rp :: .semi :: ts => do
    guard (n = name)
    return (← bit b,ts)
  | _ => none

def changingLoop (table : String) (ts : Tokens) : Option Body := do
  let (r,.word "let" :: .word name :: .gt :: .word start :: .semi :: ts) ← header table false ts
    | none
  guard (distinct [r,table] name)
  let .word target :: .dot :: .word "lastIndex" :: .gt :: .lc :: .word "valueOf" ::
    .lp :: .rp :: .lc :: ts := ts | none
  guard (target = r)
  let (before,.word n :: .gt :: .word assigned :: .semi :: ts) ← same name ts | none
  guard (n = name)
  let ((),ts) ← property r ts
  let (v,ts) ← signed ts
  let ((),.word "return" :: .word "lastIndex" :: .semi :: .rc :: .rc :: .semi :: ts)
    ← lockEnd ts | none
  let ((),ts) ← condition r ts
  let ((),ts) ← last r ts
  let (want,.rp :: .semi :: ts) ← signed ts | none
  let (after,[.rc]) ← same name ts | none
  return ⟨← bit start,before,← bit assigned,v,want,after⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "const" :: .word table :: .gt :: .lb :: ts := ts.map Lex.Token.kind | none
  guard (distinct [] table)
  let (rs,ts) ← rows 32 ts
  guard (!rs.isEmpty)
  let ts ← basicLoop table ts
  let ts ← fixedLoop table ts
  let b ← changingLoop table ts
  return ⟨b,rs⟩

end JsProof.Test262.RegExpExecMatrix
