import Test262TemporalConstruct

/-!
Restricted diagnostics may interpolate only already bound primitive
strings. Mark them with a non-IdentifierName token. Such a token cannot
stand for a StringLiteral in a declaration, an argument or an array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Values

abbrev Tokens := TemporalLex.Tokens

/-- 0 for no substitutions, then arg, descr and offset respectively.
    Each higher scope includes the lower scopes. -/
def diagnostic (scope : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (scope,cs)
  | '$'::'{'::'a'::'r'::'g'::'}'::cs => diagnostic (max 1 scope) cs
  | '$'::'{'::'d'::'e'::'s'::'c'::'r'::'}'::cs => diagnostic (max 2 scope) cs
  | '$'::'{'::'o'::'f'::'f'::'s'::'e'::'t'::'}'::cs => diagnostic 3 cs
  | c::cs => if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then
      diagnostic scope cs else none

def tag (scope : Nat) : String := "#diagnostic" ++ toString scope

/-- Separators are allowed only *between* two digits. -/
def bigTail (acc : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | 'n'::cs => if cs.head?.any idPart then none else some (acc,cs)
  | '_'::d::cs => if digit d then bigTail (acc*10+(d.toNat-48)) cs else none
  | d::cs => if digit d then bigTail (acc*10+(d.toNat-48)) cs else none

def big (c : Char) (cs : List Char) : Option (Nat × List Char) := do
  guard (digit c)
  guard (c != '0' || cs.head? == some 'n')
  bigTail (c.toNat-48) cs

def scanWith (readLabel : List Char → Option (Nat × List Char)) : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (scope,t) ← readLabel cs
    return ⟨.js (.word (tag scope)),line⟩ :: (← scanWith readLabel fuel false t)
  | fuel+1,line,c::cs => do
    if let some (n,t) := big c cs then
      return ⟨.big n,line⟩ :: (← scanWith readLabel fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scanWith readLabel fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scanWith readLabel fuel false t)

abbrev scan := scanWith (diagnostic 0)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported ISO test token"

def message (scope : Nat) : Tokens → Option Tokens
  | ⟨.js (.str _),_⟩::ts => some ts
  | ⟨.js (.word marker),_⟩::ts =>
    if (List.range (scope+1)).any (fun i => tag i == marker) then some ts else none
  | _ => none

end JsProof.Test262.TemporalInvalid
