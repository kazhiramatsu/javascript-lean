import Test262FieldSyntax

/-!
The class reader separates method installation from field initialization.
Every supported name and initializer is pure. An initialized field may
end before an identifier on a new line, with operator words excluded.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

def scalar : Read Scalar
  | ⟨.word "true",_⟩ :: rest => some (.literal (.flag true),rest)
  | ⟨.word "false",_⟩ :: rest => some (.literal (.flag false),rest)
  | ⟨.word "undefined",_⟩ :: rest => some (.literal .undef,rest)
  | ⟨.word "null",_⟩ :: rest => some (.literal .null,rest)
  | ⟨.natural n,_⟩ :: rest => some (.natural n,rest)
  | ⟨.text t,_⟩ :: rest => some (.literal (.text t),rest)
  | ⟨.word s,_⟩ :: rest =>
    if Realm.available s then some (.variableName s,rest) else none
  | _ => none

def labelArg : Read Label
  | ⟨.word s,_⟩ :: rest =>
    if Realm.available s then some (.variableName s,rest) else none
  | ⟨.natural n,_⟩ :: rest => some (.natural n,rest)
  | ⟨.text s,_⟩ :: rest => some (.text s,rest)
  | _ => none

def brackets (ts : Tokens) : Option (Label × Tokens) := do
  let (key,rest) ← labelArg (← eat .lb ts)
  return (key,← eat .rb rest)

def binding : Read String
  | ⟨.word tag,_⟩ :: ⟨.word name,_⟩ :: ⟨.assign,_⟩ :: rest =>
    if tag = "var" ∨ tag = "const" ∨ tag = "let" then some (name,rest) else none
  | _ => none

def statementEnd (ts : Tokens) : Option Tokens :=
  match ts with
  | [] => some []
  | ⟨.semi,_⟩ :: rest => some rest
  | ⟨.word kw,true⟩ :: _ => if kw = "in" ∨ kw = "instanceof" then none else some ts
  | _ => none

private def seed : Read Seed
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest => some (.symbol,rest)
  | ⟨.word "function",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ ::
    ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: rest => some (.function,rest)
  | ⟨.text s,_⟩ :: rest => some (.text s,rest)
  | _ => none

def readBinding (ts : Tokens) : Option (Binding × Tokens) := do
  let (name,ts) ← binding ts
  guard (Realm.available name)
  let (value,rest) ← seed ts
  return (⟨name,value⟩,← statementEnd rest)

def prelude : Nat → Tokens → Option (List Binding × Tokens)
  | 0, _ => none
  | n+1, ts => do
    if let some (b,rest) := readBinding ts then
      let (other,tail) ← prelude n rest
      return (b :: other,tail)
    return ([],ts)

/-- A bracket or star after an initializer can continue its expression. -/
def nextField (initialized : Bool) : Kind → Bool
  | .word kw => kw != "in" && kw != "instanceof"
  | .text _ | .natural _ => true
  | .lb | .star => !initialized
  | _ => false

def fieldEnd (initialized : Bool) : Tokens → Option Tokens
  | [] => none
  | t :: tail =>
    if t.kind = .semi then some tail
    else if t.kind = .rc ∨ (t.line = true ∧ nextField initialized t.kind = true)
      then some (t :: tail)
    else none

theorem end_source {initialized ts rest} (hit : fieldEnd initialized ts = some rest) :
    (∃ line, ts = ⟨.semi,line⟩ :: rest) ∨
    (ts = rest ∧ ∃ t tail, ts = t :: tail ∧
      (t.kind = .rc ∨ (t.line = true ∧ nextField initialized t.kind = true))) := by
  cases ts with
  | nil => cases hit
  | cons t tail =>
    rw [fieldEnd] at hit
    split at hit
    · rename_i semi; cases hit
      left; refine ⟨t.line,?_⟩; rw [← semi]
    split at hit
    · rename_i legal; cases hit; exact .inr ⟨rfl,t,tail,rfl,legal⟩
    · cases hit

theorem cannot_continue (line : Bool) (tail : Tokens) :
    fieldEnd true (⟨.lb,line⟩ :: tail) = none ∧
    fieldEnd true (⟨.star,line⟩ :: tail) = none := by
  cases line <;> exact ⟨rfl,rfl⟩

private def staticPart : Tokens → Bool × Tokens
  | ⟨.word "static",line⟩ :: tok :: tail =>
    match tok.kind with
    | .assign | .semi | .rc => (false,⟨.word "static",line⟩ :: tok :: tail)
    | _ => (true,tok :: tail)
  | ts => (false,ts)

def fieldLabel : Read Label
  | ⟨.word name,_⟩ :: rest => do
    guard (safeWord name && name != "get" && name != "set" && name != "async" &&
      name != "accessor" && name != "constructor")
    return (.text (units name),rest)
  | ⟨.natural n,_⟩ :: rest => some (.natural n,rest)
  | ⟨.text t,_⟩ :: rest => some (.text t,rest)
  | ts => brackets ts

def readField (ts : Tokens) : Option (Item × Tokens) := do
  let (flag,ts) := staticPart ts
  let (key,rest) ← fieldLabel ts
  if let some init := eat .assign rest then
    let (value,tail) ← scalar init
    return (⟨flag,key,value⟩,← fieldEnd true tail)
  return (⟨flag,key,.literal .undef⟩,← fieldEnd false rest)

def readMethod (ts : Tokens) : Option (Element × Tokens) := do
  let (flag,ts) := staticPart ts
  let star := eat .star ts
  let (name,rest) ← word (star.getD ts)
  guard (safeWord name && ordinary (.string (units name)))
  let body ← eat .lc (← eat .rp (← eat .lp rest))
  let expr ← eat (.word "return") body
  let ⟨_,false⟩ :: _ := expr | none
  let (value,tail) ← scalar expr
  let b : Body := {result := .value (.literal (← value.datum))}
  let member : Member := if star.isSome then .generator name ⟨[],b⟩
    else .method name .ordinary b
  return (⟨flag,member⟩,← eat .rc ((eat .semi tail).getD tail))

def elements (ms : List Element) (is : List Item) :
    Nat → Tokens → Option (List Element × List Item × Tokens)
  | _, ⟨.rc,_⟩ :: rest => some (ms.reverse,is.reverse,rest)
  | 0, _ => none
  | n+1, ⟨.semi,_⟩ :: rest => elements ms is n rest
  | n+1, ts => do
    if let some (method,rest) := readMethod ts then
      return ← elements (method :: ms) is n rest
    let (field,rest) ← readField ts
    elements ms (field :: is) n rest

private def headClass : Tokens → Option (String × Bool × Tokens)
  | ⟨.word "class",_⟩ :: ⟨.word name,_⟩ :: ⟨.lc,_⟩ :: ts => some (name,false,ts)
  | ts => do
    let (name,rest) ← binding ts
    return (name,true,← eat .lc (← eat (.word "class") rest))

private def construct (cls : String) (ts : Tokens) : Option (String × Tokens) := do
  let (name,ts) ← binding ts
  guard (Realm.available name)
  let after ← eat (.word cls) (← eat (.word "new") ts)
  let rest ← if let some tail := eat .lp after then eat .rp tail else some after
  return (name,← statementEnd rest)

def subject (ts : Tokens) : Option (Subject × Tokens) := do
  let (before,ts) ← prelude 9 ts
  let (name,expr,ts) ← headClass ts
  guard (classBinding name)
  let (methods,fields,tail) ← elements [] [] 64 ts
  let rest ← if expr then statementEnd tail else some ((eat .semi tail).getD tail)
  let init := construct name rest
  return (⟨before,name,expr,methods,fields,init.map Prod.fst⟩,(init.map Prod.snd).getD rest)
end JsProof.Test262.Classes.Fields
