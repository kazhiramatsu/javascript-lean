import Test262BindingSyntax
import Test262RealmNames

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
Tokens share the checked Script reader and line information. The four
extra spellings have a character outside IdentifierName. No ordinary
word can produce them. A private name is one token, with no trivia or
line terminator between # and its identifier.
-/
open JsProof.Test262.Runtime (Lexeme Token)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  match c, cs with
  | '.', '.' :: '.' :: rest => return (.symbol (.word "..."), rest)
  | '<', _ => return (.symbol (.word "<"), cs)
  | '>', _ => return (.symbol (.word ">"), cs)
  | '#', a :: tail =>
    guard (idStart a)
    let (.symbol (.word name), ts) ← Runtime.Lex.read false line a tail | none
    return (.symbol (.word ("#" ++ name)), ts)
  | _, _ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel+1, line, c :: cs => do
    let (part, more) ← extra line c cs
    let tail ← scan fuel part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported binding token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | cons : extra line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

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
      | none => simp [scan, step] at h
      | some pair =>
        obtain ⟨part, more⟩ := pair
        cases next : scan fuel part.after more with
        | none => simp [scan, step, next] at h
        | some rest =>
          simp [scan, step, next] at h
          subst ts
          exact .cons step (ih next)

namespace Read

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | _, [] => none
  | k :: ks, t :: ts => if k = t.lexeme then take ks ts else none

def parent (ts : Tokens) := take [.lp, .rp] ts

-- Restrict the realm to fresh lower-case/underscore-initial variables.
-- The other spellings are syntax, intrinsic and harness names.
def variableName (x : String) : Bool :=
  Realm.available x && !["arrayContains", "async", "using"].contains x

def variableId : Reader String
  | ⟨.word x,_⟩ :: more => if variableName x then some (x,more) else none
  | _ => none

def literal : Reader Value
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.number n,_⟩ :: ts => some (.num n,ts)
  | ⟨.str s,_⟩ :: ts => some (.str s,ts)
  | _ => none

def ref (ts : Tokens) : Option (Atom × Tokens) :=
  match literal ts with
  | some (v,rest) => some (.const v,rest)
  | none => do
    let (x,rest) ← variableId ts
    return (.read x,rest)

def key : Reader Key
  | ⟨.str s,_⟩ :: ts => do return (.name (← stringName s),ts)
  | ⟨.number n,_⟩ :: ts => some (.index n,ts)
  | ⟨.word x,_⟩ :: ts => if fieldName x then some (.name x,ts) else none
  | _ => none

def items (stop : Lexeme) (hole : Option α) (read : Reader α) : Nat → Reader (List α)
  | 0, _ => none
  | _+1, [] => none
  | n+1, t :: tail => do
    if t.lexeme = stop then return ([],tail)
    if t.lexeme = .comma then
      let value ← hole
      let (xs, later) ← items stop hole read n tail
      return (value :: xs,later)
    let (value, k :: rest) ← read (t :: tail) | none
    if k.lexeme = stop then return ([value],rest)
    guard (k.lexeme = .comma)
    let (xs, later) ← items stop hole read n rest
    return (value :: xs,later)

def optSemi : Tokens → Tokens
  | ⟨.semi,_⟩ :: ts => ts
  | ts => ts

def distinct [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinct xs

end Read

end JsProof.Test262.Destructuring

namespace JsProof.Test262.Destructuring
private def latin (body : String) : List Char := body.toByteArray.data.toList.map Char.ofUInt8

private theorem same_latin (body : String) : latin body = bytes body := by
  unfold latin bytes
  generalize body.toByteArray.data.toList = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.map_cons,ih]
    have eq : (Char.ofUInt8 b).toNat = b.toNat := rfl
    rw [← eq,Char.ofNat_toNat]

private theorem nbytes (body : String) : (bytes body).length = body.utf8ByteSize := by
  unfold bytes
  rw [List.length_map]
  rfl

def lexLatin (body : String) : Result Tokens :=
  let chars := latin body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported binding token"

theorem lexLatin_eq (body : String) : lexAll body = lexLatin body := by
  unfold lexAll lexLatin
  dsimp only
  rw [same_latin]
  cases scan ((bytes body).length+1) false (bytes body) <;> rfl

def lexSize (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (body.utf8ByteSize+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported binding token"

theorem lexSize_eq (body : String) : lexAll body = lexSize body := by
  unfold lexAll lexSize
  dsimp only
  rw [nbytes]
  cases scan (body.utf8ByteSize+1) false (bytes body) <;> rfl

def lexSizedLatin (body : String) : Result Tokens :=
  let chars := latin body
  match scan (body.utf8ByteSize+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported binding token"

theorem lexSizedLatin_eq (body : String) : lexAll body = lexSizedLatin body := by
  unfold lexAll lexSizedLatin
  dsimp only
  rw [same_latin,nbytes]
  cases scan (body.utf8ByteSize+1) false (bytes body) <;> rfl

end JsProof.Test262.Destructuring
