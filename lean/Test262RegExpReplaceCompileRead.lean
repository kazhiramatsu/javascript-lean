import Test262RegExpReplaceCompileRun

/-! One pair of global variables, optionally reassigned. Only
synchronous function expressions with a single compile call and a
literal return are admitted. Return cannot cross a line terminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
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
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpLiveCursor (safe simple inner)

abbrev lexAll := RegExpArrowScan.lexAll

def editExpr (r : String) : Reader Edit
  | .word name :: .dot :: .word "compile" :: .lp :: .text p :: ts => do
    guard (name == r && simple p)
    let (f,ts) ← match ts with
      | .comma :: .text f :: .rp :: tail => if inner f then some (some f,tail) else none
      | .rp :: tail => some (none,tail)
      | _ => none
    let .semi :: .word "return" :: .text s :: .semi :: tail := ts | none
    return (⟨p,f,s⟩,tail)
  | _ => none

def rhs (r : String) : Reader (Bool × Text)
  | .word name :: .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb :: .lp ::
    .text s :: .comma :: ts => do
    guard (name = r)
    return ((true,s),ts)
  | .text s :: .dot :: .word "replace" :: .lp :: .word name :: .comma :: ts => do
    guard (name = r)
    return ((false,s),ts)
  | _ => none

def same (dest : String) : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word n ::
    .comma :: .text s :: .rp :: .semi :: ts => do
    guard (n = dest)
    return (s,ts)
  | _ => none

def row (r d : String) (p flags : Text) (ts : Tokens) : Option (Row × Tokens) := do
  guard (simple p && flags == [103])
  let ((direct,s),.word "function" :: .lp :: .rp :: .lc :: ts) ← rhs r ts | none
  let (e,.rc :: .rp :: .semi :: ts) ← editExpr r ts | none
  let (expected,ts) ← same d ts
  return (⟨p,flags,direct,s,e,expected⟩,ts)

def init : Reader (String × Text × Text)
  | .word r :: .gt :: .word "RegExp" :: .lp :: .text p :: .comma ::
    .text f :: .rp :: .semi :: ts => some ((r,p,f),ts)
  | _ => none

def rows (name dest : String) : Nat → Reader (List Row)
  | _,[] => some ([],[])
  | 0,_ => none
  | fuel+1,ts => do
    let ((r,p,f),.word d :: .gt :: ts) ← init ts | none
    guard (r = name ∧ d = dest)
    let (a,ts) ← row r d p f ts
    let (rs,tail) ← rows name dest fuel ts
    return (a :: rs,tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: ts := ts.map Lex.Token.kind | none
  let ((n,p,f),.word "var" :: .word d :: .gt :: ts) ← init ts | none
  guard (safe [] n && safe [n] d)
  let (r,ts) ← row n d p f ts
  let (rs,[]) ← rows n d 5 ts | none
  return ⟨n,d,r :: rs⟩

end JsProof.Test262.RegExpReplaceCompile
