import Test262ModuleAsyncSyntax

/-!
Use the Module lexical goal with no Annex B comments.
Line terminators inside comments count for throw, return, arrows and
the selected automatic semicolon insertion points. A restricted RegExp
creates a fresh object with no observable regular-expression behavior.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

open JsProof.Test262.Runtime (Lexeme)

namespace Read

-- The grammar consumes this sentinel only at an expression start.
-- Division, captures, character escapes and RegExp operations are absent.
def extra (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/', a :: '.' :: b :: '/' :: 'g' :: rest => do
    guard (idStart a && a != '$' && idStart b && b != '$' && !rest.head?.any idPart)
    return (.symbol (.word "/./g"),rest)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (p,tail) ← extra line c cs
    let rest ← scan n p.after tail
    return p.emit line rest

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | next : extra line c cs = some (p,more) → Scanned p.after more ts →
      Scanned line (c :: cs) (p.emit line ts)

theorem scanned {fuel line body ts} (h : scan fuel line body = some ts) :
    Scanned line body ts := by
  induction fuel generalizing line body ts with
  | zero =>
    cases body with
    | nil => cases h; exact .done
    | cons => cases h
  | succ fuel ih =>
    cases body with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : extra line c cs with
      | none => simp [scan,step] at h
      | some pair =>
        obtain ⟨p,more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan,step,tail] at h
        | some xs =>
          simp [scan,step,tail] at h
          subst ts
          exact .next step (ih tail)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _ :: _,[] => none
  | x :: xs,t :: ts => if x = t.lexeme then take xs ts else none

def sameLine (ts : Tokens) := ts.head?.any (fun t => !t.line)

def name : Reader String
  | ⟨.word x,_⟩ :: tail => do
    guard (Realm.available x && x != "async" && x != "using")
    return (x,tail)
  | _ => none

def literal : Reader Datum
  | ⟨.number n,_⟩ :: tail => some (.number (.ofNat n),tail)
  | ⟨.str s,_⟩ :: tail => some (.text s,tail)
  | ⟨.word "true",_⟩ :: tail => some (.flag true,tail)
  | ⟨.word "false",_⟩ :: tail => some (.flag false,tail)
  | ⟨.word "null",_⟩ :: tail => some (.null,tail)
  | ⟨.word "NaN",_⟩ :: tail => some (.number .nan,tail)
  | ⟨.word "undefined",_⟩ :: tail => some (.undef,tail)
  | _ => none

def input (ts : Tokens) : Option (Input × Tokens) := do
  if let some (v,tail) := literal ts then return (.literal v,tail)
  let (x,tail) ← name ts
  return (.name x,tail)

def edit : Reader Edit
  | ⟨.addEq,_⟩ :: ⟨.number n,_⟩ :: tail => some (.increment n,tail)
  | ⟨.eq,_⟩ :: ts => do
    let (v,tail) ← literal ts
    return (.put v,tail)
  | _ => none

def signature (ts : Tokens) : Option (String × String × Tokens) := do
  let (a,ts) ← name (← take [.word "function",.lp] ts)
  let (b,ts) ← name (← take [.comma] ts)
  guard (a != b)
  return (a,b,← take [.rp,.lc] ts)

def method (ts : Tokens) : Option (Method × Tokens) := do
  let (a,b,ts) ← signature ts
  let (action,ts) ← match ts with
    | ⟨.word "throw",_⟩ :: tail => do
      guard (sameLine tail)
      let (i,t) ← input tail
      pure (Method.raise i,t)
    | _ => do
      let (f,ts) ← name ts
      guard (f == a || f == b)
      let (i,t) ← input (← take [.lp] ts)
      pure (if f == a then Method.fulfill i else Method.reject i,← take [.rp] t)
  let i := match action with
    | .fulfill v | .reject v | .raise v => v
  if let .name x := i then guard (x != a && x != b)
  return (action,← take [.semi,.rc] ts)

def object : Reader Entity
  | ⟨.rc,_⟩ :: tail => some (.ordinary,tail)
  | ⟨.word "then",_⟩ :: ⟨.colon,_⟩ :: ts => do
    if let some (v,t) := literal ts then return (.inert v,← take [.rc] t)
    let (m,t) ← method ts
    return (.callable m,← take [.rc] t)
  | ⟨.word "get",_⟩ :: ts => do
    let (key,t) ← name ts
    guard (key != "then")
    let (x,t) ← name (← take [.lp,.rp,.lc] t)
    let (e,t) ← edit t
    return (.getter key x e,← take [.semi,.rc,.rc] t)
  | _ => none

end Read

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match Read.scan chars.length false chars with
  | some ts => .ok ts
  | none => reject "syntax" "invalid async Module token"

theorem full_source {body ts} (ok : lexAll body = .ok ts) :
    Read.Scanned false (bytes body) ts := by
  simp only [lexAll] at ok
  split at ok
  next h =>
    cases ok
    exact Read.scanned h
  next => contradiction

end JsProof.Test262.ModuleAsync
