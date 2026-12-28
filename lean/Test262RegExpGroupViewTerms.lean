import Test262RegExpGroupViewRun

/-! Distinguish dot names, string data and indices in assertions.
Positions must be small integer literals. Object.keys compares the
entire list, including the order of names absent in this match. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroupView.Parser
open Values (Text)
open RegExpNameScan (Reader Tokens)
open RegExpNameAccess.Parser (endAssert)

def path (out : String) (d : Bool) : Reader Unit
  | .word x :: .dot :: .word "groups" :: ts => do
    guard (x = out && !d)
    return ((),ts)
  | .word x :: .dot :: .word "indices" :: .dot :: .word "groups" :: ts => do
    guard (x = out && d)
    return ((),ts)
  | _ => none

def field (out : String) (d : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (_,.dot :: token :: rest) ← path out d ts | none
  return (← RegExpNameScan.key token,rest)

def same (out : String) (d : Bool) (ts : Tokens) : Option (Query × Tokens) := do
  let (name,tail) ← field out d ts
  match tail with
  | .comma :: .word "undefined" :: more => return (.absent name,(← endAssert more).2)
  | .comma :: .text expected :: more => do
    guard (!d)
    return (.value name expected,(← endAssert more).2)
  | _ => none

def keyList : Nat → Tokens → Option (List Text × Tokens)
  | _,.text s :: .rb :: tail => some ([s],tail)
  | n+1,.text s :: .comma :: more => do
    let (ss,tail) ← keyList n more
    return (s :: ss,tail)
  | _,_ => none

def array (out : String) (d : Bool) : Reader Query
  | .word "Object" :: .dot :: .word "keys" :: .lp :: ts => do
    let (_,.rp :: .comma :: .lb :: more) ← path out d ts | none
    let (keys,tail) ← keyList more.length more
    return (.keys keys,(← endAssert tail).2)
  | ts => do
    guard d
    let (name,.comma :: .lb :: .decimal a :: .comma :: .decimal b :: .rb :: more) ←
      field out d ts | none
    guard (a ≤ 9007199254740991 ∧ b ≤ 9007199254740991)
    return (.pair name a b,(← endAssert more).2)

def assertion (out : String) (d : Bool) : Reader Query
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: tail => same out d tail
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: tail => array out d tail
  | _ => none

def assertions (out : String) (d : Bool) : Nat → Tokens → Option (List Query × Tokens)
  | _,[] => some ([],[])
  | _,.word "const" :: tail => some ([],.word "const" :: tail)
  | n+1,ts => do
    let (q,more) ← assertion out d ts
    let (qs,tail) ← assertions out d n more
    return (q :: qs,tail)
  | _,_ => none

end JsProof.Test262.RegExpGroupView.Parser
