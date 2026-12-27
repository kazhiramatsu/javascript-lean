import Test262PrivateScopeRead

/-!
The only observable assertions use SameValue or assert.throws(TypeError).
A callback must contain exactly the tested call. The lexer preserves line
breaks for ASI, return, throw and arrow body recognition.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

def rootName (s : String) : Bool := className s || Realm.available s

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (name,rest) ← word ts
  guard (rootName name)
  if let some tail := eat .dot rest then
    let (key,tail) ← word tail
    guard (ordinary key || key == "prototype")
    return (⟨name,some key⟩,tail)
  return (⟨name,none⟩,rest)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  if let some (v,tail) := literal ts then return (.literal v,tail)
  let (p,rest) ← path ts
  return (.object p,rest)

def arguments (ts : Tokens) : Option (List Argument × Tokens) := do
  if let some rest := eat .rp ts then return ([],rest)
  let (a,rest) ← argument ts
  if let some rest := eat .comma rest then
    let (b,rest) ← argument rest
    return ([a,b],← eat .rp rest)
  return ([a],← eat .rp rest)

def receiver (ts : Tokens) : Option (Rebind × Tokens) := do
  if let some rest := eat .lc ts then return (.fresh,← eat .rc rest)
  let (p,rest) ← path ts
  return (.other p,rest)

def finalKey (ts : Tokens) : Option ((Path × String) × Tokens) := do
  let (name,rest) ← word ts
  guard (rootName name)
  let (k,rest) ← word (← eat .dot rest)
  if let ⟨.dot,_⟩ :: ⟨.word next,_⟩ :: tail := rest then
    if next != "call" then
      guard (ordinary k || k == "prototype")
      return ((⟨name,some k⟩,next),tail)
  return ((⟨name,none⟩,k),rest)

def expression (ts : Tokens) : Option (Expr × Tokens) := do
  let ((base,key),ts) ← finalKey ts
  if let some rest := eat .dot ts then
    guard (ordinary key)
    let (who,rest) ← receiver (← eat .lp (← eat (.word "call") rest))
    return (.call ⟨base,key,who,[]⟩,← eat .rp rest)
  if let some rest := eat .lp ts then
    guard (ordinary key)
    let (args,rest) ← arguments rest
    return (.call ⟨base,key,.same,args⟩,rest)
  guard (key == "_v" || ordinary key)
  return (.read base key,ts)

def request (ts : Tokens) : Option (Call × Tokens) := do
  let (.call req,rest) ← expression ts | none
  return (req,rest)

def close (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩ :: ⟨.text _,_⟩ :: rest := ts then
    return ← terminate (← eat .rp rest)
  terminate (← eat .rp ts)

def assertion (ts : Tokens) : Option (Cmd × Tokens) := do
  let (kind,ts) ← word (← eat .dot ts)
  let ts ← eat .lp ts
  if kind == "sameValue" then
    let (expr,ts) ← expression ts
    let (v,rest) ← literal (← eat .comma ts)
    return (.same expr v,← close rest)
  guard (kind == "throws")
  let ts ← eat .comma (← eat (.word "TypeError") ts)
  let (req,rest) ← request (← eat .lc (← simple (← eat (.word "function") ts)))
  return (.throws req,← close (← eat .rc (← terminate rest)))

def cmd (ts : Tokens) : Option (Cmd × Tokens) := do
  if let some rest := eat (.word "assert") ts then return ← assertion rest
  if let some rest := eat (.word "let") ts then
    let (name,rest) ← word rest
    guard (Realm.available name)
    let rest ← eat .assign rest
    if let some tail := eat .lc rest then
      return (.create name none,← terminate (← eat .rc tail))
    let (p,rest) ← path (← eat (.word "new") rest)
    return (.create name (some p),← terminate (← simple rest))
  let (req,rest) ← request ts
  return (.effect req,← terminate rest)

def cmds (rev : List Cmd) : Nat → Tokens → Option (List Cmd)
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, ⟨.semi,_⟩ :: ts => cmds rev n ts
  | n+1, ts => do
    let (c,rest) ← cmd ts
    cmds (c::rev) n rest

def parse (ts : Tokens) : Option Program := do
  let (main,rest) ← subject ts
  let steps ← cmds [] (rest.length+1) rest
  if steps.any Cmd.observed then return ⟨main,steps⟩
  else none

theorem parsed_observation {ts p} (ok : parse ts = some p) :
    p.cmds.any Cmd.observed = true := by
  rw [parse] at ok
  cases parsed : subject ts with
  | none => rw [parsed] at ok; cases ok
  | some pair =>
    rcases pair with ⟨main,rest⟩
    rw [parsed] at ok
    change (cmds [] (rest.length+1) rest >>= fun steps =>
      if steps.any Cmd.observed then some (Program.mk main steps) else none) = some p at ok
    cases result : cmds [] (rest.length+1) rest with
    | none => rw [result] at ok; cases ok
    | some steps =>
      rw [result] at ok
      change (if steps.any Cmd.observed then some (Program.mk main steps) else none) = some p at ok
      split at ok
      · rename_i yes
        cases ok
        exact yes
      · cases ok
end JsProof.Test262.Classes.PrivateScope
