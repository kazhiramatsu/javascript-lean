import Test262RegExpReplaceGetterRun

/-! A synchronous, immediately invoked function, a single getter,
and a named function declaration returning the computed property.
The argument binding is checked separately from the getter key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceGetter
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
open RegExpReplaceCompile (Edit Receiver Edited edit edited Implements Effect fnObject initial send Sent sent)
open RegExpLiveCursor (safe simple)

abbrev lexAll := RegExpArrowScan.lexAll

def literal : Reader (String × Text)
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "var" :: .word n :: .gt ::
    .word rx :: .semi :: ts => do
    let p ← RegExpModifier.spelling rx
    guard (safe [] n && simple p.pattern && p.code == [103])
    return ((n,p.pattern),ts)
  | _ => none

def property (r : String) (p : Text) : Reader (String × Text × Edit)
  | .word "var" :: .word b :: .gt :: .lc :: .word "get" :: .word k :: .lp :: .rp ::
    .lc :: ts => do
    let label := (bytes k).map Char.toNat
    guard (safe [r] b && identifier k && label == p)
    let (e,.rc :: .rc :: .semi :: tail) ← RegExpReplaceCompile.editExpr r ts | none
    return ((b,label,e),tail)
  | _ => none

def replacer (r b : String) : Reader (String × String)
  | .word "function" :: .word f :: .lp :: .word a :: .rp :: .lc ::
    .word "return" :: .word o :: .lb :: .word j :: .rb :: .semi :: .rc :: ts => do
    guard (safe [r,b] f && safe [r,b,f] a && o == b && j == a)
    return ((f,a),ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((r,p),ts) ← literal (ts.map Lex.Token.kind)
  let ((b,k,e),ts) ← property r p ts
  let ((f,a),.word "var" :: .word d :: .gt :: ts) ← replacer r b ts | none
  guard (safe [r,b,f,a] d)
  let ((true,s),.word name :: .rp :: .semi :: ts) ← RegExpReplaceCompile.rhs r ts | none
  guard (name = f)
  let (expected,[.rc,.rp,.lp,.rp,.semi]) ← RegExpReplaceCompile.same d ts | none
  return ⟨⟨r,b,f,a,d⟩,p,k,e,s,expected⟩

end JsProof.Test262.RegExpReplaceGetter
