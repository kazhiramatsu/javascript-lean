import Test262ClassBindingsRead

/-!
Only a leading optional local declaration is admitted in each static
block. The entire body is checked even past a throw. Private identifiers
must be lexically contiguous after the hash sign.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

namespace Read
open Classes (eat word literal)

def expression (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (v,tail) := literal ts then return (.scalar v,tail)
  if let some rest := take [.word "new",.dot,.word "target"] ts then return (.newTarget,rest)
  if let some rest := take [.word "this",.dot,.word "name"] ts then return (.functionName,rest)
  if let some rest := eat (.word "this") ts then return (.receiver,rest)
  if let some rest := take [.word "super",.dot] ts then
    let (k,tail) ← key rest
    return (.parent k,tail)
  let (x,ts) ← name ts
  if let ⟨.dot,_⟩::⟨.hidden k,_⟩::rest := ts then return (.hidden x k,rest)
  return (.read x,ts)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some rest := eat (.word "throw") ts then
    let ⟨.word x,false⟩::tail := rest | none
    guard (Realm.scriptIdentifier x)
    return (.raise x,← eat .semi tail)
  let (x,ts) ← name ts
  let (v,ts) ← expression (← eat .assign ts)
  return (.assign x v,← eat .semi ts)

def commands : Nat → Reader (List Command)
  | _,⟨.rc,_⟩::tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (c,ts) ← command ts
    let (rest,ts) ← commands n ts
    return (c::rest,ts)

def localBinding (ts : Tokens) : Option (Local × Tokens) := do
  let ⟨.word kw,_⟩::ts := ts | none
  guard (kw == "let" || kw == "var")
  let (x,ts) ← name ts
  let (v,ts) ← literal (← eat .assign ts)
  return (⟨x,kw == "let",v⟩,← eat .semi ts)

def block (ts : Tokens) : Option (Block × Tokens) := do
  let localVar := localBinding ts
  let (steps,ts) ← commands 8 ((localVar.map Prod.snd).getD ts)
  return (⟨localVar.map Prod.fst,steps⟩,ts)

def field (k : String) (ts : Tokens) : Option (Element × Tokens) := do
  let parens := eat .lp ts
  let ts := parens.getD ts
  let dest : Option (String × Tokens) := do
    let (x,tail) ← name ts
    return (x,← eat .assign tail)
  let (v,tail) ← expression ((dest.map Prod.snd).getD ts)
  let tail ← if parens.isSome then eat .rp tail else some tail
  return (.field k (dest.map Prod.fst) v,← eat .semi tail)

def element (ts : Tokens) : Option (Element × Tokens) := do
  if let some tail := eat (.word "static") ts then
    if let some rest := eat .lc tail then
      let (b,rest) ← block rest
      return (.block b,rest)
    if let ⟨.hidden k,_⟩::rest := tail then
      guard (Realm.scriptIdentifier k)
      let (v,rest) ← literal (← eat .assign rest)
      return (.hidden k v,← eat .semi rest)
    let (k,rest) ← key tail
    return ← field k (← eat .assign rest)
  let (k,ts) ← key ts
  let (p,ts) ← probe (← take [.lp,.rp,.lc] ts)
  return (.method k p,ts)

def elements : Nat → Reader (List Element)
  | _,⟨.rc,_⟩::tail => some ([],tail)
  | 0,_ => none
  | n+1,ts => do
    let (m,ts) ← element ts
    let (rest,ts) ← elements n ts
    return (m::rest,ts)

def classTail (f : Form) (ts : Tokens) : Option ((Heritage × List Element) × Tokens) := do
  let (base,ts) ← heritage ts
  let (items,ts) ← elements 10 (← eat .lc ts)
  match f with
  | .declared .. => return ((base,items),(eat .semi ts).getD ts)
  | .assigned .. => return ((base,items),← Classes.terminate ts)

end Read
end JsProof.Test262.ClassBindings
