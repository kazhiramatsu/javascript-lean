import Test262ClassRead

/- Synchronous Test262 scripts. The intrinsic identifiers, class names
   and local bindings are disjoint. Calls through .call have an explicit
   alternate receiver. A throwing constructor may bind a callback-local
   var whose value does not escape. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values

def newBinding : Read (String × String)
  | ⟨.word decl,_⟩ :: ts => do
    guard (decl == "var" || decl == "let" || decl == "const")
    let (name,ts) ← word ts
    let (cls,ts) ← word (← eat (.word "new") (← eat .assign ts))
    guard (localName name && className cls)
    return ((name,cls),← eat .rp (← eat .lp ts))
  | _ => none

private def argument : Read Datum
  | ⟨.rp,_⟩ :: ts => some (.undef,ts)
  | ts => do
    let (v,ts) ← literal ts
    return (v,← eat .rp ts)

def readInvocation (ts : Tokens) : Option (Invocation × Tokens) := do
  let (source,ts) ← word ts
  let (method,ts) ← word (← eat .dot ts)
  if let some ts := eat .dot ts then
    let (receiver,ts) ← word (← eat .lp (← eat (.word "call") ts))
    if let some ts := eat .comma ts then
      let (v,ts) ← literal ts
      return (⟨source,method,some receiver,v⟩,← eat .rp ts)
    return (⟨source,method,some receiver,.undef⟩,← eat .rp ts)
  let (v,ts) ← argument (← eat .lp ts)
  return (⟨source,method,none,v⟩,ts)

private def attempt (ts : Tokens) : Option (Attempt × Tokens) := do
  if let some ((_,cls),ts) := newBinding ts then return (.construct cls,ts)
  let (i,ts) ← readInvocation ts
  return (.invoke i,ts)

private def throwsAssertion (ts : Tokens) : Option (Statement × Tokens) := do
  let ts ← eat .comma (← eat (.word "TypeError") ts)
  let ts ← eat .lp (← eat (.word "function") ts)
  let (test,ts) ← attempt (← eat .lc (← eat .rp ts))
  return (.throws test,← eat .rc (← terminate ts))

def methodName (w : String) (ts : Tokens) : Option Tokens := do
  eat (.word w) (← eat .dot ts)

def ownKey : Read Text
  | ⟨.text key,_⟩ :: ts => do return (key,← eat .rp ts)
  | _ => none

private def ownAssertion : Read Statement
  | ⟨.bang,_⟩ :: ts => do
    let ts ← methodName "prototype" (← eat (.word "Object") ts)
    let ts ← methodName "call" (← methodName "hasOwnProperty" ts)
    let (root,ts) ← word (← eat .lp ts)
    let proto := methodName "prototype" ts
    let (k,ts) ← ownKey (← eat .comma (proto.getD ts))
    -- Constructor function name/length properties are outside the model.
    guard (k.head? == some 35)
    return (.own root proto.isSome k false,ts)
  | ts => do
    let (root,ts) ← word ts
    let ts ← methodName "hasOwnProperty" (← methodName "prototype" ts)
    let (k,ts) ← ownKey (← eat .lp ts)
    return (.own root true k true,ts)

def assertion (cell : Option String) : Read Statement
  | ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ts => do
    let ts ← eat .lp ts
    if let ⟨.word name,_⟩ :: ⟨.comma,_⟩ :: rest := ts then
      guard (cell == some name)
      let (v,ts) ← literal rest
      return (.captured v,ts)
    let (i,ts) ← readInvocation ts
    let (v,ts) ← literal (← eat .comma ts)
    return (.same i v,ts)
  | ⟨.dot,_⟩ :: ⟨.word "throws",_⟩ :: ts => do throwsAssertion (← eat .lp ts)
  | ⟨.lp,_⟩ :: ts => ownAssertion ts
  | _ => none

def assertionEnd : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.text _,_⟩ :: ts => eat .rp ts
  | ts => eat .rp ts

private def statements (cell : Option String) (names : List String) (rev : List Statement)
    (tested : Bool) : Nat → Tokens → Option (List Statement)
  | _, [] => if tested then some rev.reverse else none
  | 0, _ => none
  | n+1, ⟨.semi,_⟩ :: ts => statements cell names rev tested n ts
  | n+1, ⟨.word "assert",_⟩ :: ts => do
    let (s,ts) ← assertion cell ts
    statements cell names (s::rev) true n (← terminate (← assertionEnd ts))
  | n+1, ts => do
    if let some ((name,cls),ts) := newBinding ts then
      guard (!names.contains name)
      return ← statements cell (name::names) (.make name cls::rev) tested n (← terminate ts)
    let (i,ts) ← readInvocation ts
    statements cell names (.effect i::rev) tested n (← terminate ts)

private def program (cell : Option String) (rev : List ClassDecl) : Nat → Tokens → Option Program
  | 0, _ => none
  | n+1, ⟨.semi,_⟩ :: ts => program cell rev n ts
  | n+1, ts => do
    if let some (d,rest) := declaration cell rev ts then
      return ← program cell (d::rev) n rest
    guard (!rev.isEmpty)
    let body ← statements cell [] [] false (ts.length+1) ts
    return ⟨rev.reverse,body⟩

-- One captured var can be bound before the classes. Camel-case names
-- avoid all supported parameter names, local bindings and reserved words.
-- Exclude preexisting camel-case properties of the standard global and
-- the two synchronous harness scripts as well.
def cellName (s : String) : Bool :=
  match bytes s with
  | [] => false
  | first::rest =>
    decide ('a' ≤ first ∧ first ≤ 'z') &&
    rest.all (fun c => decide (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z'))) &&
    rest.any (fun c => decide ('A' ≤ c ∧ c ≤ 'Z')) &&
    !["globalThis","isFinite","isNaN","parseInt","parseFloat","decodeURI","encodeURI",
      "decodeURIComponent","encodeURIComponent","isNegativeZero","isPrimitive",
      "formatIdentityFreeValue","formatSimpleValue","compareArray"].contains s

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "var",_⟩::⟨.word name,_⟩::rest := ts then
    if cellName name then return ← program (some name) [] (ts.length+1) (← terminate rest)
  program none [] (ts.length+1) ts

end JsProof.Test262.Classes
