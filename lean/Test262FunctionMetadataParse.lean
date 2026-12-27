import Test262FunctionMetadataMembers

/-!
Every helper argument and descriptor attribute is read from the source.
Parenthesized and property assignment targets remain distinct from bare
identifier references, which enable the named evaluation of an anonymous RHS.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

namespace Read
open Classes.Restricted.Read (take word eat flag nat)

def request (label : Text) (ts : Tokens) : Option (Request × Tokens) := do
  let ts ← eat .lc ts
  let (expected,ts) ← if let some rest := take [.word "value",.colon] ts then do
    if let some (text,tail) := quoted rest then
      pure (some (Expected.text text),← eat .comma tail)
    else
      let (n,tail) ← nat rest
      pure (some (Expected.number n),← eat .comma tail)
  else some (none,ts)
  let (w,ts) ← flag (← take [.word "writable",.colon] ts)
  let (e,ts) ← flag (← take [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← flag (← take [.comma,.word "configurable",.colon] ts)
  let ts ← eat .rc ((eat .comma ts).getD ts)
  return (⟨label,expected,w,e,c⟩,ts)

def verify (ts : Tokens) : Option (Command × Tokens) := do
  let (target,ts) ← expression (← eat .lp ts)
  let (k,ts) ← quoted (← eat .comma ts)
  let (spec,ts) ← request k (← eat .comma ts)
  return (.verify target spec,← take [.rp,.semi] ts)

def compare (ts : Tokens) : Option (Command × Tokens) := do
  if let some rest := take [.dot,.word "notSameValue",.lp] ts then
    let (target,rest) ← path rest
    let (s,rest) ← quoted (← eat .comma rest)
    return (.compare .helper target s,← take [.rp,.semi] rest)
  let (target,⟨.different,_⟩::rest) ← path (← eat .lp ts) | none
  let (s,rest) ← quoted rest
  return (.compare .expression target s,← take [.rp,.semi] rest)

def names : Nat → Reader (List Command)
  | _,⟨.regular .semi,_⟩::rest => some ([],rest)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,rest) ← name (← eat .comma ts)
    let (tail,rest) ← names fuel rest
    return (.declare .variable x none::tail,rest)

def variables (kind : Binding) (ts : Tokens) : Option (List Command × Tokens) := do
  let (x,rest) ← name ts
  if let some tail := eat .eq rest then
    let (value,tail) ← expression tail
    return ([.declare kind x (some value)],← eat .semi tail)
  guard (kind == .variable)
  let (xs,tail) ← names 12 rest
  return (.declare kind x none::xs,tail)

def declare (ts : Tokens) : Option (Command × Tokens) := do
  let (value,rest) ← creation ts
  let name ← match value with
    | .classObject x .. => x
    | .function fn => if fn.kind == .arrow then none else fn.name
    | _ => none
  return (.declare .declaration name (some (.path ⟨.fresh value,[]⟩)),rest)

def destination (ts : Tokens) : Option (Destination × Tokens) := do
  if let some rest := eat .lp ts then
    let (x,tail) ← name rest
    return (.grouped x,← eat .rp tail)
  let (x,rest) ← name ts
  if let some tail := eat .dot rest then
    let (k,tail) ← name tail
    return (.property x k,tail)
  return (.plain x,rest)

def assign (ts : Tokens) : Option (Command × Tokens) := do
  let (dest,ts) ← destination ts
  let (rhs,ts) ← expression (← eat .eq ts)
  return (.assign dest rhs,← eat .semi ts)

def once (r : Reader Command) (ts : Tokens) : Option (List Command × Tokens) := do
  let (cmd,rest) ← r ts
  return ([cmd],rest)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (items,rest) ← match ts with
      | ⟨.regular (.word "var"),_⟩::tail => variables .variable tail
      | ⟨.regular (.word "const"),_⟩::tail => variables .constant tail
      | ⟨.regular (.word "let"),_⟩::tail => variables .lexical tail
      | ⟨.regular (.word "function"),_⟩::_
      | ⟨.regular (.word "class"),_⟩::_ => once declare ts
      | ⟨.regular (.word "assert"),_⟩::tail => once compare tail
      | ⟨.regular (.word "verifyProperty"),_⟩::tail => once verify tail
      | _ => once assign ts
    return items ++ (← commands fuel rest)

end Read

def parse (ts : Tokens) : Option Program := do
  let commands ← Read.commands 32 ts
  let p := Program.mk commands
  if p.observes then some p else none

theorem parsed {ts p} (ok : parse ts = some p) :
    Read.commands 32 ts = some p.commands ∧ p.observes = true := by
  rw [parse] at ok
  obtain ⟨cmds,read,ok⟩ := splitBind ok
  change (if (Program.mk cmds).observes then some (Program.mk cmds) else none) = some p at ok
  split at ok
  · rename_i seen
    cases ok
    exact ⟨read,seen⟩
  · cases ok
end JsProof.Test262.FunctionMetadata
