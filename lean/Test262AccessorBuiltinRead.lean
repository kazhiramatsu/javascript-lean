import Test262AccessorBuiltinCatch
import Test262NumeralLex

/-!
The contiguous decimal point in 1.. and 1.[ belongs to the literal. The lexer rejects 1.method. The property check repeats the same expression in the failure branch. A nullish access must be followed by both diagnostics and the exact same-realm instanceof test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorBuiltin
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)
open Values (Number)

open ProtoRealm.Read (take)
abbrev Tokens := Runtime.Tokens

def readPart (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '!', '=' :: '=' :: rest => some (.symbol (.word "!=="),rest)
  | _,_ => Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan readPart (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported built-in property access"

namespace Read

def literal : Tokens → Option (Input × Tokens)
  | ⟨.word "true",_⟩::t => some (.bool true,t)
  | ⟨.word "false",_⟩::t => some (.bool false,t)
  | ⟨.number 1,_⟩::t => some (.one,t)
  | ⟨.tenths 1 1,_⟩::t => some (.decimal,t)
  | ⟨.str s,_⟩::t => do
    guard (s = ascii "abc123")
    pure (.sample,t)
  | _ => none

def base : Tokens → Option (Input × Bool × Tokens)
  | ⟨.word "new",_⟩::⟨.word name,_⟩::⟨.lp,_⟩::t => do
    let (x,t) ← literal t
    guard (name = x.brand.label)
    pure (x,true,← take [.rp] t)
  | ts => do
    let (x,t) ← literal ts
    pure (x,false,t)

def member : Tokens → Option (Bool × Text × Tokens)
  | ⟨.dot,_⟩::⟨.word name,_⟩::t => some (false,ascii name,t)
  | ⟨.lb,_⟩::⟨.str s,_⟩::⟨.rb,_⟩::t => some (true,s,t)
  | _ => none

def action (name : Text) (t : Tokens) : Option (OperationName × Tokens) := do
  if name = ascii "length" then pure (.length,t)
  else if name = ascii "toString" then pure (.toString,← take [.lp,.rp] t)
  else if name = ascii "toFixed" then pure (.fixed,← take [.lp,.number 5,.rp] t)
  else
    guard (name = ascii "charAt")
    let ⟨.lp,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::t := t | none
    guard (n ≤ 16)
    pure (.charAt n,t)

def expression (ts : Tokens) : Option (Probe × Tokens) := do
  let (x,boxed,t) ← base ts
  let (bracket,name,t) ← member t
  let (action,t) ← action name t
  pure (⟨x,boxed,bracket,action,.undef⟩,t)

def expected : Tokens → Option (V × Tokens)
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 16)
    pure (num n,t)
  | _ => none

def failing (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::t ← take [.word "throw"] ts | none
  let ⟨.str _,_⟩::t ← take [.word "Test262Error",.lp] t | none
  take [.plus,.lp] t

def probe (ts : Tokens) : Option (Probe × Tokens) := do
  let (p,t) ← expression (← take [.word "if",.lp] ts)
  let (e,t) ← expected (← take [.word "!=="] t)
  let (again,t) ← expression (← failing (← take [.rp,.lc] t))
  guard (p = again)
  pure ({p with expected := e},← take [.rp,.rp,.semi,.rc] t)

def rest : Nat → Tokens → Option (List Probe × Tokens)
  | _,[] => some ([],[])
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← probe t
    let (ps,t) ← rest fuel t
    pure (p::ps,t)

def ordinary (ts : Tokens) : Option (Program × Tokens) := do
  let (p,t) ← probe ts
  let (ps,t) ← rest 11 t
  pure (.ordinary p ps,t)

def access (k : NilBase) (computed : Bool) (t : Tokens) : Option Tokens := do
  let x := if k = .undef then "undefined" else "null"
  let t ← take [.word x] t
  let t ← if computed then take [.lb,.str (ascii "toString"),.rb] t else take [.dot,.word "toString"] t
  take [.lp,.rp] t

def attempt (k : NilBase) (computed : Bool) (ts : Tokens) : Option Tokens := do
  let t ← access k computed (← take [.word "try",.lc] ts)
  let t ← access k computed (← failing (← take [.semi] t))
  let t ← take [.rp,.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] t
  let t ← take [.word "if",.lp,.lp,.word "e",.word "instanceof",.word "TypeError",.rp] t
  let t ← failing (← take [.word "!==",.word "true",.rp,.lc] t)
  take [.word "e",.rp,.rp,.semi,.rc,.rc] t

def caught (k : NilBase) (ts : Tokens) : Option (Program × Tokens) := do
  let t ← attempt k false ts
  pure (.caught k,← attempt k true t)

def script (ts : Tokens) := ordinary ts <|> caught .undef ts <|> caught .null ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,seen,ok⟩ := unpack ok
    cases t <;> cases ok
    exact seen
  · intro seen
    exact repack seen rfl

end JsProof.Test262.AccessorBuiltin
