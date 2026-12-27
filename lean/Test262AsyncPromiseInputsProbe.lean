import Test262AsyncPromiseInputsRead

/-!
The helper's expected records must carry the appropriate payload key. The direct guard form is restricted to plain objects and supported exact literals so Strict Equality and SameValue agree on successful comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (take message Scope variableId)

def right (s : Scope) : Reader PromiseMethod.Expr := fun ts => do
  let (x,rest) ← PromiseMethod.expr s ts
  match x with
  | .read _ | .literal _ => return (x,rest)
  | _ => none

def status : Values.Text → Option Bool
  | [102,117,108,102,105,108,108,101,100] => some false
  | [114,101,106,101,99,116,101,100] => some true
  | _ => none

def properties (s : Scope) : Reader Spec := fun ts => do
  let ⟨.str str,_⟩::tail ← take [.lc,.word "status",.colon] ts | none
  let b ← status str
  let key := if b then "reason" else "value"
  let (x,tail) ← right s (← take [.comma,.word key,.colon] tail)
  return ((b,x),← take [.rc] tail)

def specs : Nat → Scope → Reader (List Spec)
  | 0,_,_ => none
  | _+1,_,⟨.rb,_⟩::rest => some ([],rest)
  | n+1,s,ts => do
    let (first,tail) ← properties s ts
    if let some rest := take [.rb] tail then return ([first],rest)
    let (more,rest) ← specs n s (← take [.comma] tail)
    return (first::more,rest)

def field (s : Scope) (separator : Runtime.Lexeme) : Reader Probe := fun ts => do
  if let some (⟨.number n,_⟩::tail) := take [.dot,.word "length",separator] ts then
    return (.length n,tail)
  let ⟨.number i,_⟩::tail ← take [.lb] ts | none
  let (x,tail) ← right s (← take [.rb,separator] tail)
  return (.cell i x,tail)

def testSame (s : Scope) (arg : String) : Reader Probe := fun ts => do
  if let some tail := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word arg,
      .rp,.comma,.word "Array",.dot,.word "prototype"] ts then
    return (.arrayPrototype,tail)
  let tail ← take [.word arg] ts
  if let some rest := take [.comma] tail then
    let (x,tail) ← right s rest
    return (.same x,tail)
  field s .comma tail

def testClass (save : Option String) (arg : String) : Reader Probe := fun ts => do
  if let some tail := take [.word "Array",.dot,.word "isArray",.lp,.word arg,.rp] ts then
    return (.array,tail)
  let (x,tail) ← variableId (← take [.bang,.bang,.lp] ts)
  let ⟨.word name,_⟩::tail ← take [.word "instanceof"] tail | none
  let rest ← take [.rp] tail
  if name == "Promise" then
    guard (save == some x && x != arg)
    return (.promise x,rest)
  guard (x == arg)
  if name == "Array" then return (.array,rest)
  guard (name == "TypeError" || name == "Error")
  return (.instanceOf (name == "TypeError"),rest)

def readProbe (s : Scope) (arg : String) (save : Option String) : Reader Probe := fun ts => do
  if let some tail := take [.word "checkSettledPromises",.lp,.word arg,.comma,.lb] ts then
    let (items,tail) ← specs 32 s tail
    return (.settled items,tail)
  let ts ← take [.word "assert"] ts
  if let some tail := take [.lp] ts then return ← testClass save arg tail
  if let some tail := take [.dot,.word "sameValue",.lp] ts then return ← testSame s arg tail
  guard (s.free "arg")
  return (.fresh,← take [.dot,.word "notSameValue",.lp,.word arg,.comma,.word "arg"] ts)

def assertion (s : Scope) (arg : String) (save : Option String) : Reader Assertion := fun ts => do
  let (probe,tail) ← readProbe s arg save ts
  return (⟨probe,none⟩,← message tail)

def condition (s : Scope) (arg : String) : Reader Probe := fun ts => do
  if let some tail := take [.bang,.word arg] ts then return (.truth,tail)
  let tail ← take [.word arg] ts
  if let some rest := take [.dot,.word "constructor",.word "!==",.word "Array"] tail then
    return (.array,rest)
  field s (.word "!==") tail

def errorReport : Reader Values.Text := fun ts => do
  let ⟨.str msg,_⟩::tail ← take [.word "$DONE",.lp] ts | none
  return (msg,← take [.rp,.semi] tail)

def directBody : Nat → Scope → String → Reader (List Assertion)
  | 0,_,_,_ => none
  | n+1,s,arg,ts => do
    if let some tail := take [.word "$DONE",.lp,.rp,.semi,.rc] ts then return ([],tail)
    let (probe,tail) ← condition s arg (← take [.word "if",.lp] ts)
    let (msg,tail) ← errorReport (← take [.rp,.lc] tail)
    let (rest,tail) ← directBody n s arg (← take [.word "return",.semi,.rc] tail)
    return (⟨probe,some msg⟩::rest,tail)

end JsProof.Test262.AsyncPromiseInputs
