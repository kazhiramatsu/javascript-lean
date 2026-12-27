import Test262PromiseMethodSyntax
import Test262Source

/-! Accept a contiguous !== token and reject an attached decimal point
    following an integer. This keeps 1.constructor from turning into a
    valid property read when the property branch is never executed.
    The sentinel cannot arise from any IdentifierName in this grammar.
    Identifiers in executors and custom methods that name resolving
    functions are excluded from the set of free value references. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Values
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '=' :: '=' :: rest => some (.symbol (.word "!=="),rest)
  | _,_ => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    if let .symbol (.number _) := part then guard (tail.head? != some '.')
    return (part,tail)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← extra line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Promise method token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) → Scanned p.after more ts →
      Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line body ts} (h : scan fuel line body = some ts) :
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
          exact .cons step (ih tail)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _ :: _,[] => none
  | x :: xs,t :: ts => if x = t.lexeme then take xs ts else none

def sameLine (ts : Tokens) : Bool := ts.head?.any (fun t => !t.line)

def variableName (x : String) : Bool :=
  Realm.available x &&
  !["async","using","sequence","checkSequence","checkSettledPromises"].contains x

structure Scope where
  globals : List String := []
  sequence : Bool := false
  callback : Bool := false
  argument : Option String := none
  blocked : List String := []

def Scope.free (s : Scope) (name : String) : Bool :=
  s.globals.contains name && !s.blocked.contains name && s.argument != some name

def variableId : Reader String
  | ⟨.word name,_⟩ :: rest => if variableName name then some (name,rest) else none
  | _ => none

def literal : Reader Expr
  | ⟨.number n,_⟩ :: ts => some (.literal (.number (Number.ofNat n)),ts)
  | ⟨.str x,_⟩ :: ts => some (.literal (.text x),ts)
  | ⟨.word "undefined",_⟩ :: ts => some (undefined,ts)
  | ⟨.word "null",_⟩ :: ts => some (.literal .null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.literal (.flag true),ts)
  | ⟨.word "false",_⟩ :: ts => some (.literal (.flag false),ts)
  | _ => none

def expr (s : Scope) : Reader Expr
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts
  | ⟨.lc,_⟩ :: ⟨.word "then",_⟩ :: ⟨.colon,_⟩ :: ⟨.word "null",_⟩ ::
      ⟨.rc,_⟩ :: ts => some (.newObject,ts)
  | ⟨.word "new",_⟩ :: ⟨.word cls,_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (cls == "Test262Error" || cls == "Error")
    let tail := match ts with | ⟨.str _,_⟩ :: rest => rest | _ => ts
    return (if cls == "Test262Error" then .testError else .errorObject,← take [.rp] tail)
  | ⟨.word "arguments",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ts => do
    guard s.callback
    return (.arity,ts)
  | ⟨.word "sequence",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ts => do
    guard s.sequence
    return (.length,ts)
  | ts => do
    if let some pair := literal ts then return pair
    let (name,tail) ← variableId ts
    if s.argument == some name then return (.argument,tail)
    guard (s.free name)
    return (.read name,tail)

def argument (s : Scope) : Reader Expr
  | ⟨.rp,_⟩ :: ts => some (undefined,ts)
  | ts => do
    let (x,rest) ← expr s ts
    return (x,← take [.rp] rest)

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

def checkTest (s : Scope) : Reader Test
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "sameValue",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (x,tail) ← expr s ts
    let (y,rest) ← expr s (← take [.comma] tail)
    return (.same x y,← message rest)
  | ⟨.word "assert",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (x,tail) ← expr s (← take [.bang,.bang,.lp] ts)
    let ⟨.word cls,_⟩ :: more ← take [.word "instanceof"] tail | none
    guard (cls == "Promise" || cls == "TypeError")
    let rest ← message (← take [.rp] more)
    return (if cls == "Promise" then .isPromise x else .typeError x,rest)
  | ⟨.word "checkSequence",_⟩ :: ⟨.lp,_⟩ :: ⟨.word "sequence",_⟩ :: ts => do
    guard s.sequence
    return (.sequence,← message ts)
  | _ => none

def pushValue (s : Scope) (ts : Tokens) : Option (Expr × Tokens) := do
  guard s.sequence
  let (x,rest) ← expr s (← take [.word "sequence",.dot,.word "push",.lp] ts)
  return (x,← take [.rp,.semi] rest)

def block (item : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: ts => some ([],ts)
  | n+1,ts => do
    let (first,tail) ← item ts
    let (rest,more) ← block item n tail
    return (first :: rest,more)

end JsProof.Test262.PromiseMethod
