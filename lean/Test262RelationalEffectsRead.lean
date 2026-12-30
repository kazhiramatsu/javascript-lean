import Test262RelationalEffectsProgram
import Test262NumeralLex

/-!
Each own method body and its effects, operator, operand order, return value and expected result come from the complete source. Newlines before return operands and throw arguments are rejected. Numeric source literals are exact integer magnitudes through 2^53.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationalEffects
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)
open Relational (Op)
open BinaryScript (primitiveLess)

namespace Lex
open JsProof.Test262.Runtime.Lex (Part)

def read (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '<','!'::_ | '<','<'::_ | '>','>'::_ | '>','='::_ => none
  | '<','='::rest => some (.symbol (.word "<="),rest)
  | '<',rest => some (.symbol (.word "<"),rest)
  | '>',rest => some (.symbol (.word ">"),rest)
  | _,_ => Runtime.Lex.read false line c cs

abbrev scan := Numeral.Scanner.Stream.scan read
abbrev Scanned := Numeral.Scanner.Stream.Scanned read

end Lex

def lex (s : String) : JsProof.Result Tokens :=
  match Lex.scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "relational-effects" "unsupported relational token"

theorem scanned (h : lex s = .ok ts) : Lex.Scanned false (bytes s) ts := by
  unfold lex at h
  split at h
  next seen => cases h; exact Numeral.Scanner.Stream.sound seen
  next => cases h

namespace Read

def method : Tokens → Option (Method × Tokens)
  | ⟨.word "valueOf",_⟩::t => some (.value,t)
  | ⟨.word "toString",_⟩::t => some (.string,t)
  | _ => none

def op : Tokens → Option (Relational.Op × Tokens)
  | ⟨.word ">",_⟩::t => some (.gt,t)
  | ⟨.word "<=",_⟩::t => some (.le,t)
  | _ => none

def number (ts : Tokens) : Option (Number × Tokens) := do
  let (n,t) ← numberToken ts
  guard (n ≤ 2^53)
  pure (.ofNat n,t)

def literal : Tokens → Option (Datum × Tokens)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.minus,_⟩::ts => do
    let (x,t) ← number ts
    pure (.number x.negate,t)
  | ts => do
    let (x,t) ← number ts
    pure (.number x,t)

def body : List Lexeme := [.colon,.word "function",.lp,.rp,.lc]

def object (name : String) (writes : Bool) (ts : Tokens) :
    Option (Method × Number × Tokens) := do
  let (m,t) ← method (← take [.word "var",.word name,.eq,.lc] ts)
  let t ← take body t
  let t ← if writes then take [.word "accessed",.eq,.word "true",.semi] t else some t
  let (x,t) ← number (← start "return" t)
  pure (m,x,← take [.rc,.rc,.semi] (← finish t))

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def expected (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure (b,← take [.rp,.semi] t)

def observed (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "accessed",.eq,.word "false",.semi] ts
  let (a,x,t) ← object "obj1" true t
  let (b,y,t) ← object "obj2" false t
  let (operator,t) ← op (← take (same ++ [.word "obj1"]) t)
  let (result,t) ← expected (← take [.word "obj2"] t)
  let (seen,[]) ← expected (← take (same ++ [.word "accessed"]) t) | none
  pure (.observed a b x y operator result seen)

def callback (m : Method) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take ([.word m.name] ++ body) ts
  let (d,t) ← literal (← start "return" t)
  pure (d,← take [.rc] (← finish t))

def mixed (objectFirst : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "var",.word "object",.eq,.lc] ts
  let (value,t) ← callback .value t
  let (string,t) ← callback .string (← take [.comma] t)
  let t ← take [.rc,.semi,.word "if",.lp] t
  let (other,t) ← if objectFirst then
    do textToken (← take [.word "object",.word "<"] t)
  else do
    let (s,u) ← textToken t
    pure (s,← take [.word "<",.word "object"] u)
  let t ← start "throw" (← take [.rp,.lc] t)
  let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp] t)
  pure (⟨value,string,other⟩,← take [.rp,.semi,.rc] t)

def both (ts : Tokens) : Option Program := do
  let (p,t) ← mixed false ts
  let (q,[]) ← mixed true t | none
  pure (.mixed p q)

end Read

def parse (ts : Tokens) := Read.observed ts <|> Read.both ts

end JsProof.Test262.RelationalEffects
