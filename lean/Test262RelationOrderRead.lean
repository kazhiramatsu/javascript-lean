import Test262RelationOrderSyntax

/-!
Terms deliberately exclude calls through computed members, unparenthesized comma operators and indirect Function construction. The binary and comparison layers bind at distinct precedences.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open ComputedReserved.Read (take)

namespace Read
def word : Tokens → Option (String × Tokens)
  | .standard ⟨.word n,_⟩::t => some (n,t)
  | _ => none

def string : Tokens → Option (Text × Tokens)
  | .standard ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def noLine : Tokens → Option Unit
  | .standard ⟨_,false⟩::_ => some ()
  | _ => none

def localId (ts : Tokens) : Option (String × Tokens) := do
  let (n,t) ← word ts
  guard (localName n)
  pure (n,t)

def referenceId (ts : Tokens) : Option (String × Tokens) := do
  let (n,t) ← word ts
  guard (localName n || (root n).isSome)
  pure (n,t)

def boolean : Tokens → Option (Bool × Tokens)
  | .standard ⟨.word "true",_⟩::t => some (true,t)
  | .standard ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def literal : Tokens → Option (Datum × Tokens)
  | .standard ⟨.word "true",_⟩::t => some (.flag true,t)
  | .standard ⟨.word "false",_⟩::t => some (.flag false,t)
  | .standard ⟨.word "undefined",_⟩::t => some (.undef,t)
  | .standard ⟨.word "void",_⟩::.standard ⟨.number 0,_⟩::t => some (.undef,t)
  | .standard ⟨.word "null",_⟩::t => some (.null,t)
  | .standard ⟨.word "Infinity",_⟩::t => some (.number Number.posInfinity,t)
  | .standard ⟨.number n,_⟩::t => do
    guard (n ≤ 1)
    pure (.number (Number.ofNat n),t)
  | .standard ⟨.str s,_⟩::t => some (.text s,t)
  | _ => none

def objectLiteral : Tokens → Option (Atom × Tokens)
  | .standard ⟨.lc,_⟩::.standard ⟨.rc,_⟩::t => some (.fresh none,t)
  | .standard ⟨.lc,_⟩::.standard ⟨.word k,_⟩::t => do
    guard (k = "fooProp" ∨ k = "phylum")
    let (s,t) ← string (← take [.colon] t)
    pure (.fresh (some (k,s)),← take [.rc] t)
  | _ => none

def body (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.lp,.rp,.lc] ts
  match t with
  | .standard ⟨.rc,_⟩::t => pure (.empty,t)
  | .standard ⟨.word "throw",_⟩::.standard ⟨.str s,false⟩::t => do
    pure (.throwing s,← take [.semi,.rc] t)
  | .standard ⟨.word "return",_⟩::.standard ⟨.number 0,false⟩::t => do
    pure (.zero,← take [.rc] t)
  | .standard ⟨.word "this",_⟩::t => do
    let (v,t) ← string (← take [.dot,.word "name",.eq] t)
    pure (.field "name" (.text v),← take [.rc] t)
  | _ => none

def atom : Tokens → Option (Atom × Tokens)
  | .standard ⟨.word "new",_⟩::t => do
    let (id,t) ← referenceId t
    guard (id ≠ "Function" ∧ id ≠ "this")
    pure (.construct id,t)
  | .standard ⟨.word "function",_⟩::t => do
    let (b,t) ← body t
    pure (.closure b,t)
  | .standard ⟨.lb,_⟩::.standard ⟨.rb,_⟩::t => some (.array,t)
  | .standard ⟨.word id,_⟩::.standard ⟨.lp,_⟩::t => do
    if localName id then pure (.call id,← take [.rp] t)
    else
      guard (["Boolean","Number","String","TypeError","Error","ReferenceError"].contains id)
      let (v,t) ← literal t
      pure (.apply id v,← take [.rp] t)
  | ts =>
    objectLiteral ts <|>
    (do let (v,t) ← literal ts; pure (.literal v,t)) <|>
    (do let (id,t) ← referenceId ts; pure (.name id,t))

def operand : Tokens → Option (Term × Tokens)
  | .standard ⟨.lp,_⟩::.standard ⟨.word n,_⟩::.standard ⟨.eq,_⟩::t => do
    guard (localName n)
    let (v,t) ← atom t
    let (last,t) ← atom (← take [.comma] t)
    pure (.assign n v last,← take [.rp] t)
  | .standard ⟨.lp,_⟩::t => do
    let (v,t) ← atom t
    pure (.atom v,← take [.rp] t)
  | ts => do
    let (v,t) ← atom ts
    pure (.atom v,t)

def relation (ts : Tokens) : Option (Binary × Tokens) := do
  let (left,t) ← operand ts
  let (name,t) ← word t
  let op ← match name with
    | "in" => some Operator.member
    | "instanceof" => some Operator.instanceOf
    | _ => none
  let (right,t) ← operand t
  pure (⟨left,op,right⟩,t)

def enclosed (ts : Tokens) : Option (Binary × Tokens) := do
  let (b,t) ← relation (← take [.lp] ts)
  pure (b,← take [.rp] t)

def notEqual : Tokens → Option Tokens
  | .notEqual::t => some t
  | _ => none

def positive (ts : Tokens) : Option (Test × Tokens) := do
  let (b,t) ← relation ts <|> enclosed ts
  match t with
  | .notEqual::t =>
    (do let (v,t) ← boolean t; pure (.expect b v,t)) <|>
    (do let (other,t) ← relation t; pure (.agree b other,t))
  | _ => pure (.expect b false,t)

def inspect (ts : Tokens) : Option (Test × Tokens) := do
  let (id,t) ← localId ts
  let (field,t) ← word (← take [.dot] t)
  if field = "hasOwnProperty" then
    let (name,t) ← string (← take [.lp] t)
    guard (name = units "phylum")
    pure (.ownAbsent id name,← take [.rp] t)
  else
    guard (["constructor","hole","notexist"].contains field)
    let (rhs,t) ← atom (← notEqual t)
    pure (.value id field rhs,t)

def condition : Tokens → Option (Test × Tokens)
  | .standard ⟨.bang,_⟩::t => do
    let (b,t) ← enclosed t
    pure (.expect b true,t)
  | ts => positive ts <|> inspect ts

end Read

end JsProof.Test262.RelationOrder
