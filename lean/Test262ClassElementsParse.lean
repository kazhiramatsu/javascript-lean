import Test262ClassElementsRead

/-!
One class, one instance and a nonempty sequence of compareArray calls.
The expected vectors contain only primitive literals. Neither Object
nor the harness can be shadowed by either declaration.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Elements
open Values Objects

private def binding : Tokens → Option Tokens
  | ⟨.word "var",_⟩ :: ts | ⟨.word "let",_⟩ :: ts | ⟨.word "const",_⟩ :: ts => some ts
  | _ => none

private def beginClass : Tokens → Option (String × Bool × Tokens)
  | ⟨.word "class",_⟩ :: ⟨.word name,_⟩ :: ⟨.lc,_⟩ :: rest => some (name,true,rest)
  | ts => do
    let (name,tail) ← word (← binding ts)
    let head ← eat (.word "class") (← eat .assign tail)
    return (name,false, ← eat .lc head)

def subject (ts : Tokens) : Option (Subject × Tokens) := do
  let (name,decl,start) ← beginClass ts
  guard (Classes.className name)
  let (members,tail) ← items 32 start
  let after ← match tail with
    | ⟨.semi,_⟩ :: rest => some rest
    | ⟨_,line⟩ :: _ => if decl || line then some tail else none
    | [] => none
  let (localVar,more) ← word (← binding after)
  guard (Classes.localName localVar)
  let init ← eat (.word "new") (← eat .assign more)
  let args ← eat .lp (← eat (.word name) init)
  let c : Subject := ⟨name,localVar,decl,members⟩
  guard (c.checked)
  return (c, ← eat .semi (← eat .rp args))

private def receiver (c : Subject) (ts : Tokens) : Option (Bool × Tokens) := do
  let (name,rest) ← word ts
  if name = c.className then return (true,rest)
  guard (name = c.instanceName)
  return (false,rest)

private def access (c : Subject) (ts : Tokens) : Option (Bool × String × Tokens) := do
  let (s,tail) ← receiver c ts
  let (label,rest) ← identifierName (← eat .dot tail)
  return (s,label,rest)

private def scalar (c : Subject) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (s,label,tail) ← access c ts
  if let some args := eat .lp tail then
    let next ← eat .rp args
    if let some more := eat .dot next then
      let call ← eat .lp (← eat (.word "next") more)
      let rest ← eat (.word "value") (← eat .dot (← eat .rp call))
      return (.resume s label,rest)
    return (.call s label,next)
  return (.field s label,tail)

private def vector (read : Read α) : Nat → Tokens → Option (List α × Tokens)
  | 0, _ => none
  | n+1, ts => do
    let (value,tail) ← read ts
    if let some rest := eat .rb tail then return ([value],rest)
    let (others,rest) ← vector read n (← eat .comma tail)
    return (value :: others,rest)

private def list (read : Read α) (ts : Tokens) : Option (List α × Tokens) := do
  let tail ← eat .lb ts
  if let some rest := eat .rb tail then return ([],rest)
  vector read 32 tail

def actual (c : Subject) (ts : Tokens) : Option (Actual × Tokens) := do
  if let some start := eat (.word "Object") ts then
    let (op,tail) ← word (← eat .dot start)
    let args ← eat .lp tail
    if op = "keys" then
      let (s,rest) ← receiver c args
      return (.keys s, ← eat .rp rest)
    guard (op = "getOwnPropertyNames")
    let member ← eat .dot (← eat (.word c.className) args)
    return (.prototypeNames, ← eat .rp (← eat (.word "prototype") member))
  if (eat .lb ts).isSome then
    let (xs,rest) ← list (scalar c) ts
    return (.list xs,rest)
  let (s,label,tail) ← access c ts
  return (.vector s label, ← eat .rp (← eat .lp tail))

def comparison (c : Subject) (ts : Tokens) : Option (Comparison × Tokens) := do
  let call ← eat .dot (← eat (.word "assert") ts)
  let args ← eat .lp (← eat (.word "compareArray") call)
  let (xs,next) ← actual c args
  let (ys,rest) ← list literal (← eat .comma next)
  return (⟨xs,ys⟩, ← eat .semi (← eat .rp rest))

def comparisons (c : Subject) : Nat → Tokens → Option (List Comparison)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (a,rest) ← comparison c ts
    return a :: (← comparisons c n rest)

def parse (ts : Tokens) : Option Program := do
  let (c,tail) ← subject ts
  let assertions ← comparisons c 32 tail
  guard (!assertions.isEmpty)
  return ⟨c,assertions⟩

end JsProof.Test262.Classes.Elements
