import Test262StringProtocolOverrideTerms
import Test262RegExpArrowScan

/-! Resolve the protocol at both ends of each call. Keep the presence
or absence of save and restore paired, with the same global binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open RegExpProtocol.Parser (kind computed)

abbrev lexAll := RegExpArrowScan.lexAll

def target (k : RegExpProtocol.Kind) : Tokens → Option Tokens
  | .word "RegExp"::.dot::.word "prototype"::ts => computed k ts
  | _ => none

def capture (k : RegExpProtocol.Kind) : Reader (Option String)
  | .word "var"::.word name::.gt::xs => do
    let .semi::xs ← target k xs | none
    return (some name,xs)
  | ts => some (none,ts)

def complete (k : RegExpProtocol.Kind) : Option String → Tokens → Bool
  | none,[] => true
  | some name,xs =>
    match target k xs with
    | some [.gt,.word varName,.semi] => decide (varName = name)
    | _ => false
  | _,_ => false

def literalUnit (n : Nat) := RegExpLiveCursor.simple [n]

def follow (counter : String) (k : RegExpProtocol.Kind) (ts : Tokens) :
    Option (Option Follow) := do
  if ts.isEmpty then return none
  guard (permitted k)
  let (saved,.word n::.gt::.decimal 0::.semi::ts) ← capture k ts | none
  guard (n = counter)
  let .gt::.word "function"::ts ← target k ts | none
  let (body,.semi::ts) ← callback k counter ts | none
  let (s,.text q::.rp::ts) ← headCall k ts | none
  guard (!q.isEmpty && q.all literalUnit)
  let (observe,ts) ← comparison counter ts
  guard (complete k saved ts)
  return some ⟨saved,q,body,⟨s,.undef,observe⟩⟩

def program : Tokens → Option Program
  | .word "var"::.word count::.gt::.decimal 0::.semi::.word "var"::.word name::.gt::
    .lc::.lb::.word "Symbol"::.dot::.word hook::.rb::ts => do
    let k ← kind hook
    let (body,.rc::.semi::ts) ← callback k count ts | none
    let (x,ts) ← action count k name ts
    let second ← follow count k ts
    let p : Program := ⟨count,name,k,⟨body,x⟩,second⟩
    guard (RegExpCartesian.distinct [] p.names)
    return p
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  program (ts.map Lex.Token.kind)

end JsProof.Test262.StringProtocolOverride
