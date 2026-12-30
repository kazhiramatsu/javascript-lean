import Test262RegExpUnicodeRowsGroups
import Test262GlobalNames

/-! Complete direct checks or one trailing helper declaration followed
by calls on fresh literals. No mutable global reference is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpUnicodeRows
open Objects
open Values (Text)
open RegExpCursor (Context create)
open RegExpUnicodeExec (invoke invoked Invoked Result inspect Observed)
open StringScripts (World)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpUnicodeScan.lexAll

def literal (spelling : String) : Option Text := do
  let '/' :: cs := bytes spelling | none
  let (.literal pattern [117],[]) ← RegExpSetScan.pattern false [] cs | none
  guard ((compile pattern).isSome)
  return pattern

def query (equal : Bool) : Reader Query
  | .dot :: .word "exec" :: .lp :: .text s :: .rp :: .comma :: ts => do
    match equal,ts with
    | true,.word "null" :: .rp :: .semi :: rest => return (⟨s,none⟩,rest)
    | false,.lb :: .text expected :: .rb :: .rp :: .semi :: rest =>
      return (⟨s,some expected⟩,rest)
    | _,_ => none
  | _ => none

def row : Reader (String × Query)
  | .word "assert" :: .dot :: .word m :: .lp :: .word target :: ts => do
    guard (m == "sameValue" || m == "compareArray")
    let (q,rest) ← query (m == "sameValue") ts
    return ((target,q),rest)
  | _ => none

def sequence (arg : String) : Nat → List Query → Reader (List Query)
  | _,rev,.rc :: rest => if rev.isEmpty then none else some (rev.reverse,rest)
  | n+1,rev,ts => do
    let ((name,q),tail) ← row ts
    guard (name == arg)
    sequence arg n (q :: rev) tail
  | _,_,_ => none

def sites (name : String) (qs : List Query) : Tokens → Option Program
  | [] => some []
  | .word id :: .lp :: .word rx :: .rp :: .semi :: ts => do
    guard (id == name)
    return ⟨← literal rx,qs⟩ :: (← sites name qs ts)
  | _ => none

def safe (s : String) :=
  Realm.scriptIdentifier s && !["assert","eval","arguments","compareArray"].contains s

def groups : Nat → Tokens → Option Program
  | _,[] => some []
  | _,.word "function" :: .word f :: .lp :: .word arg :: .rp :: .lc :: ts => do
    guard (safe f && safe arg)
    let (qs,tail) ← sequence arg 20 [] ts
    guard (!tail.isEmpty)
    sites f qs tail
  | n+1,ts => do
    let ((source,q),tail) ← row ts
    return ⟨← literal source,[q]⟩ :: (← groups n tail)
  | 0,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  groups 64 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpUnicodeRows
