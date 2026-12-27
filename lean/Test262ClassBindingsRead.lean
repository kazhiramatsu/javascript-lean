import Test262ClassBindingsSyntax

/-!
Strict-safe bindings and templates for closure bodies. A class expression
is consumed with its own outer assignment. Never turn a line break after
return into a value-bearing return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

namespace Read
open Classes (eat word literal)

def take : List Kind → Tokens → Option Tokens
  | [], ts => some ts
  | k::ks,ts => do take ks (← eat k ts)

def name (ts : Tokens) : Option (String × Tokens) := do
  let (x,ts) ← word ts
  guard (Realm.scriptIdentifier x)
  return (x,ts)

def key (ts : Tokens) : Option (String × Tokens) := do
  let (x,ts) ← name ts
  guard (!["name","length","caller","prototype","get","set","call","apply","bind"].contains x)
  return (x,ts)

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  if let some tail := eat (.word "return") ts then
    let ⟨.word x,false⟩::tail := tail | none
    guard (Realm.scriptIdentifier x)
    return (.read x,← take [.semi,.rc] tail)
  let (x,ts) ← name ts
  let (v,tail) ← literal (← eat .assign ts)
  return (.write x v,← take [.semi,.rc] tail)

def function (ts : Tokens) : Option (Probe × Tokens) := do
  probe (← take [.word "function",.lp,.rp,.lc] ts)

def initial (ts : Tokens) : Option (Initial × Tokens) := do
  if let some rest := take [.word "new",.word "Test262Error",.lp,.rp] ts then
    return (.harness,rest)
  if let some (p,rest) := function ts then return (.capture p,rest)
  let (v,rest) ← literal ts
  return (.value v,rest)

def parent (ts : Tokens) : Option (List Binding × Tokens) := do
  let (f,ts) ← name (← eat (.word "function") ts)
  let (k,ts) ← key (← take [.lp,.rp,.lc,.rc,.word f,.dot] ts)
  let (v,ts) ← literal (← eat .assign ts)
  return ([⟨f,false,.parent k v⟩],← eat .semi ts)

def declaration (ts : Tokens) : Option (List Binding × Tokens) := do
  if let some result := parent ts then return result
  let ⟨.word kw,_⟩::ts := ts | none
  guard (kw == "let" || kw == "var")
  let lexical := kw == "let"
  let (x,ts) ← name ts
  if let some tail := eat .assign ts then
    let (v,rest) ← initial tail
    return ([⟨x,lexical,v⟩],← eat .semi rest)
  let first : Binding := ⟨x,lexical,.value .undef⟩
  if let some tail := eat .comma ts then
    let (y,rest) ← name tail
    return ([first,⟨y,lexical,.value .undef⟩],← eat .semi rest)
  return ([first],← eat .semi ts)

def prelude : Nat → Reader (List Binding)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    if let some (chunk,tail) := declaration ts then
      let (more,tail) ← prelude n tail
      return (chunk ++ more,tail)
    return ([],ts)

def form (ts : Tokens) : Option (Form × Tokens) := do
  if let some tail := eat (.word "class") ts then
    let (x,tail) ← name tail
    return (.declared x,tail)
  let (result,ts) ← name (← eat (.word "var") ts)
  let ts ← take [.assign,.word "class"] ts
  if let some (x,tail) := name ts then return (.assigned result (some x),tail)
  return (.assigned result none,ts)

def stamp (ts : Tokens) : Option (Stamp × Tokens) := do
  let (x,ts) ← name ts
  let (p,ts) ← function (← eat .assign ts)
  return (⟨x,p⟩,ts)

def heritage (ts : Tokens) : Option (Heritage × Tokens) := do
  let some ts := eat (.word "extends") ts | return (.absent,ts)
  if let some tail := eat .lp ts then
    let (a,tail) ← stamp tail
    let (b,tail) ← stamp (← eat .comma tail)
    return (.closures a b,← eat .rp tail)
  let (x,ts) ← name ts
  return (.parent x,ts)

end Read
end JsProof.Test262.ClassBindings
