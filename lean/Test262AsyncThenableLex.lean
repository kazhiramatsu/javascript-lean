import Test262AsyncThenableSyntax

/-!
A contiguous !== is a single token. Number tokens use the M2 exact integer limit. The only global bindings in the language are a fixed whitelist of user object names and the two independent counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open JsProof.Test262.Runtime (Lexeme)
open AsyncPromiseIter (take noBreak)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '\xc2', '\xa0' :: rest => some (.space line,rest)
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
  | none => reject "syntax" "unsupported thenable token"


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


structure Scope where
  declarations : List Decl := []
  counter : Bool := false
  sequence : Option Nat := none

def Scope.find (s : Scope) (x : String) : Option Decl :=
  s.declarations.find? (fun d => d.name == x)

def Scope.fresh (s : Scope) (name : String) : Bool :=
  ["thenable","resolver","fulfiller","rejector","lateRejector","simulation",
   "rejection","value","poisonedThen","thenableValue"].contains name &&
    (s.find name).isNone

def Scope.declare (s : Scope) (name : String) (p : Property) : Scope :=
  {s with declarations := s.declarations ++ [⟨name,4+s.declarations.length,p⟩]}

def word : Reader String
  | ⟨.word x,_⟩::rest => some (x,rest)
  | _ => none

def value (s : Scope) : Reader Async.Value
  | ⟨.word "undefined",_⟩::rest => some (Async.undef,rest)
  | ⟨.number n,_⟩::rest => some (PromiseMethod.number n,rest)
  | ⟨.str txt,_⟩::rest => some (.scalar (.text txt),rest)
  | ⟨.word name,_⟩::rest => do return ((← s.find name).value,rest)
  | _ => none

def arrow (ts : Tokens) : Option Tokens := do take [.arrow] (← noBreak ts)

def names : Reader (List String) := fun ts => do
  if let some rest := take [.rp] ts then return ([],rest)
  let (x,ts) ← word ts
  if let some rest := take [.rp] ts then return ([x],rest)
  let (y,ts) ← word (← take [.comma] ts)
  return ([x,y],← take [.rp] ts)

inductive Form where
  | block | short
  deriving Repr

def closure : Reader (List String × Form) := fun ts => do
  if let some ts := take [.word "function",.lp] ts then
    let (xs,ts) ← names ts
    return ((xs,.block),← take [.lc] ts)
  let (xs,ts) ← match take [.lp] ts with
    | some ts => names ts
    | none => do
      let (x,ts) ← word ts
      pure ([x],ts)
  let ts ← arrow ts
  if let some rest := take [.lc] ts then return ((xs,.block),rest)
  return ((xs,.short),ts)

end JsProof.Test262.AsyncThenable
