import Test262ComputedRead

/-!
The opening declaration, all computed elements, a possible construction
and every assignment and assertion are read from the token stream. The class binding and
its local instance have disjoint name alphabets. String and assert cannot
be shadowed by any declaration. Both strict and sloppy variants admit
these statements with the same observable semantics.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

private def startCell (ts : Tokens) : Option (Global × Tokens) := do
  let (label,tail) ← word (← eat (.word "var") ts)
  guard (Classes.cellName label)
  return (.cell label, ← eat .semi tail)

private def startVariable (ts : Tokens) : Option (Global × Tokens) := do
  let (x,tail) ← localIdent (← eat (.word "let") ts)
  if let some more := eat .semi tail then return (.localVar x .undef,more)
  let (v,after) ← literal (← eat .assign tail)
  return (.localVar x v, ← eat .semi after)

private def startFunction (ts : Tokens) : Option (Global × Tokens) := do
  let fn ← eat (.word "function") ts
  if let some entry := eat (.binary .multiply) fn then
    let (x,params) ← localIdent entry
    let (v,rest) ← returnBlock (← eat .rp (← eat .lp params))
    return (.generator x v,rest)
  let (x,tail) ← localIdent fn
  let braces ← eat .rp (← eat .lp tail)
  return (.emptyFunction x, ← eat .rc (← eat .lc braces))

private def letOrVar (ts : Tokens) : Option Tokens :=
  eat (.word "let") ts <|> eat (.word "var") ts

private def instanceOf (g : Global) (name : String) (ts : Tokens) : Option (String × Tokens) := do
  let (target,after) ← localIdent (← letOrVar ts)
  guard (g.free target)
  let cls ← eat (.word "new") (← eat .assign after)
  let tail ← eat (.word name) cls
  return (target, ← eat .semi (← eat .rp (← eat .lp tail)))

private def classStart : Tokens → Option (String × Bool × Tokens)
  | ⟨.word "class",_⟩ :: ⟨.word name,_⟩ :: ⟨.lc,_⟩ :: tail =>
    if Classes.className name then some (name,true,tail) else none
  | ⟨.word declaration,_⟩ :: ⟨.word name,_⟩ :: ⟨.assign,_⟩ :: ⟨.word "class",_⟩ ::
    ⟨.lc,_⟩ :: tail =>
    if (declaration == "let" || declaration == "var") && Classes.className name then
      some (name,false,tail)
    else none
  | _ => none

private def source (g : Global) (ts : Tokens) : Option (Subject × List Item × Tokens) := do
  if let some (name,decl,body) := classStart ts then
    let (items,next) ← elements g false 16 body
    let after ← match next with
      | ⟨.semi,_⟩ :: rest => some rest
      | ⟨.word "var",line⟩ :: _ | ⟨.word "let",line⟩ :: _ | ⟨.word "assert",line⟩ :: _ =>
        if decl || line then some next else none
      | _ => none
    if let some (receiver,rest) := instanceOf g name after then
      return (.classType name (some receiver) decl,items,rest)
    return (.classType name none decl,items,after)
  let (name,after) ← localIdent (← letOrVar ts)
  guard (g.free name)
  let rhs ← eat .assign after
  let wrapped := eat .lp rhs
  let body ← eat .lc (wrapped.getD rhs)
  let (items,rest) ← elements g true 16 body
  let endToken ← if wrapped.isSome then eat .rp rest else some rest
  return (.object name,items,← eat .semi endToken)

def Subject.holds : Subject → String → Bool
  | .object target, x => target == x
  | .classType name receiver _, x => x == name || receiver == some x

private def reference (s : Subject) (id : String) (ts : Tokens) : Option (Receiver × Tokens) := do
  guard (s.holds id)
  if let ⟨.dot,_⟩ :: ⟨.word "prototype",_⟩ :: tail := ts then
    let .classType name .. := s | none
    guard (id = name)
    return (.prototype name,tail)
  return (.binding id,ts)

private def keySource (g : Global) : Tokens → Option (Expression × Bool × Tokens)
  | ⟨.word "String",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (key,rest) ← expression g ts
    return (key,true,← eat .rp rest)
  | ts => do
    let (key,rest) ← expression g ts
    return (key,false,rest)

private def operation : Read Access
  | ⟨.assign,_⟩ :: ts => do
    let (v,rest) ← literal ts
    return (.assign v,rest)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.invoke,ts)
  | ts => some (.get,ts)

def actual (g : Global) (subject : Subject) (ts : Tokens) : Option (Actual × Tokens) := do
  let (id,tail) ← word ts
  if g.canRead id || g == .cell id then return (.binding id,tail)
  let (ref,more) ← reference subject id tail
  let (expr,viaString,next) ← keySource g (← eat .lb more)
  let (op,after) ← operation (← eat .rb next)
  return (.access ref expr viaString op,after)

/-- A bare write can precede an assertion. It has its own mandatory
    semicolon and contributes its post-state to that assertion. -/
private def assignment (g : Global) (s : Subject) (ts : Tokens) : Option (Assignment × Tokens) := do
  let (.access target key viaString (.assign rhs),rest) ← actual g s ts | none
  return (⟨target,key,viaString,rhs⟩,← eat .semi rest)

def assertion (g : Global) (s : Subject) (ts : Tokens) : Option (Assertion × Tokens) := do
  let (before,start) := match ts with
    | ⟨.word "assert",_⟩ :: _ => (none,ts)
    | _ => match assignment g s ts with
      | some (a,rest) => (some a,rest)
      | none => (none,ts)
  let name ← eat .dot (← eat (.word "assert") start)
  let args ← eat .lp (← eat (.word "sameValue") name)
  let (read,tail) ← actual g s args
  let (expected,rest) ← literal (← eat .comma tail)
  let (message,tail) := match rest with
    | ⟨.comma,_⟩ :: ⟨.text msg,_⟩ :: tail => (some msg,tail)
    | _ => (none,rest)
  return (⟨read,expected,message,before⟩, ← eat .semi (← eat .rp tail))

def assertions (g : Global) (s : Subject) : Nat → Tokens → Option (List Assertion)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (a,rest) ← assertion g s ts
    return a :: (← assertions g s n rest)

def parse (ts : Tokens) : Option Program := do
  let (g,body) := (startVariable ts <|> startFunction ts <|> startCell ts).getD (.empty,ts)
  let (subject,items,rest) ← source g body
  let statements ← assertions g subject 32 rest
  guard (!statements.isEmpty)
  return ⟨g,subject,items,statements⟩

end JsProof.Test262.Classes.WithComputed
