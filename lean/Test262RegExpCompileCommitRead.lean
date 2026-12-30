import Test262RegExpCompileCommitRun
import Test262RegExpArrowScan

/-! One fresh literal and a locked numeric descriptor. Primitive
patterns and optional flag strings only. Every observation names that
binding. Compile failures must occur inside a TypeError arrow. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpCompileCommit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpRecompile (Machine Parsed runtime)
open Objects.RegExpRecompile (Compiled)

abbrev lexAll := RegExpArrowScan.lexAll

def value (b : String) : Option Bool :=
  if b = "true" then some true else if b = "false" then some false else none

def plain (s f : Text) := s.all RegExpCell.plain && f.all (fun c => [105,109].contains c)

def observation (name : String) : Reader Command
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .word r ::
    .comma :: .text k :: .rp :: .dot :: .word "writable" :: .comma :: .word b ::
    .rp :: .semi :: ts => do
    guard (r = name ∧ Key.string k = lastKey)
    return (.descriptor (← value b),ts)
  | .word r :: .dot :: .word "lastIndex" :: .comma :: .decimal n :: .rp :: .semi :: ts => do
    guard (r = name ∧ n ≤ 9007199254740991)
    return (.inspect (.index n),ts)
  | .word r :: .dot :: .word "test" :: .lp :: .text s :: .rp :: .comma :: .word b ::
    .rp :: .semi :: ts => do
    guard (r = name)
    return (.inspect (.test s (← value b)),ts)
  | .word r :: .dot :: .word k :: .comma :: .word b :: .rp :: .semi :: ts => do
    guard (r = name)
    let f ← RegExpFlags.order.find? (fun f => f.spelling == k)
    return (.property f (← value b),ts)
  | _ => none

def command (name : String) : Reader Command
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => observation name ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .lp :: .rp :: .word "=>" :: .word r :: .dot :: .word "compile" :: .lp :: .text s ::
    ts => do
    guard (r = name)
    let (flags,.rp :: .semi :: rest) ← RegExpRecompile.Parser.flags ts | none
    guard (plain s (flags.getD []))
    return (.recompile s flags,rest)
  | _ => none

def commands (name : String) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← command name ts
    return c :: (← commands name n rest)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var" :: .word r :: .gt :: .word rx :: .semi :: rest :=
    ts.map Lex.Token.kind | none
  guard (RegExpRecompile.Parser.legal r && r != "Object")
  let x ← RegExpRecompile.Parser.literal rx
  guard (plain x.pattern x.flags)
  let (.action (.lock n),tail) ← RegExpRecompile.Parser.descriptor r rest | none
  let cs ← commands r 56 tail
  guard (cs.any fun c => match c with | .recompile .. => true | _ => false)
  return ⟨r,x,n,cs⟩

end JsProof.Test262.RegExpCompileCommit
