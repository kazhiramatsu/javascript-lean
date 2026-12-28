import Test262ValueChoiceScript

/-!
The expression parser reuses the runtime lexer and M2 precedence strategy. It accepts bitwise operations on two exact numeric literals, all logical operations, conditionals and parentheses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)
open Values (Datum Text Number)
open GeneratorMeta (num ascii key str unpack repack)
open Objects (Object ObjectId Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

namespace Scanner
open JsProof.Test262.Runtime.Lex (Part)

/-- Contiguous punctuators only. A skipped branch is still fully lexed. -/
def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '?','?'::'='::_ | '&','&'::'='::_ | '|','|'::'='::_ => none
  | '?','?'::t => some (.symbol (.word "??"),t)
  | '?','.'::_ => none
  | '?',t => some (.symbol (.word "?"),t)
  | '&','&'::t => some (.symbol .both,t)
  | '|','|'::t => some (.symbol (.word "||"),t)
  | '&','='::_ | '|','='::_ | '^','='::_ => none
  | '&',t => some (.symbol (.word "&"),t)
  | '|',t => some (.symbol (.word "|"),t)
  | '^',t => some (.symbol (.word "^"),t)
  | '!','='::'='::t => some (.symbol (.word "!=="),t)
  | c,t => Runtime.Lex.read false line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

theorem compound (line : Bool) (tail : List Char) :
    piece line '?' ('?'::'='::tail) = none ∧
    piece line '&' ('&'::'='::tail) = none ∧
    piece line '|' ('|'::'='::tail) = none := ⟨rfl,rfl,rfl⟩

end Scanner

def lex (s : String) : JsProof.Result Tokens :=
  let cs := bytes s
  match Scanner.scan (cs.length+1) false cs with
  | none => JsProof.reject "logical" "unsupported choice expression token"
  | some ts => .ok ts

namespace Read

def data : Reader Datum
  | ⟨.number n,_⟩::t => some (.number (.ofNat n),t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | _ => none

def localName : String → Bool
  | "x" | "y" | "z" | "s" | "str" | "sym" | "obj" => true
  | _ => false

def method (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word name,.lp,.rp,.lc] ts
  take [.word "null",.semi,.rc] (← AsyncFromSync.start "return" t)

def atom : Reader Atom
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.object false,t)
  | ⟨.lc,_⟩::t => do
    let t ← method "toString" t
    let t ← method "valueOf" (← take [.comma] t)
    pure (.object true,← take [.rc] t)
  | ⟨.word "Symbol",_⟩::t => do pure (.symbol,← take [.lp,.rp] t)
  | ⟨.word "poison",_⟩::t => do pure (.call false,← take [.lp,.rp] t)
  | ⟨.word "morePoison",_⟩::t => do pure (.call true,← take [.lp,.rp] t)
  | ts =>
    match data ts with
    | some (d,t) => some (.literal d,t)
    | none =>
      match ts with
      | ⟨.word s,_⟩::t => if localName s then some (.variableRead s,t) else none
      | _ => none

def primary (nested : Reader Formula) : Reader Formula
  | ⟨.lp,_⟩::t => do
    let (e,t) ← nested t
    pure (e,← take [.rp] t)
  | t => do
    let (a,t) ← atom t
    pure (.leaf a,t)

def bitop : String → Option Bits
  | "&" => some .andBits
  | "|" => some .orBits
  | "^" => some .xorBits
  | _ => none

def operand (nested : Reader Formula) : Reader Formula
  | ⟨.bang,_⟩::t => do
    let (a,t) ← primary nested t
    pure (.neg a,t)
  | ts@(⟨.number x,_⟩::⟨.word op,_⟩::⟨.number y,_⟩::t) =>
    match bitop op with
    | some b => some (.leaf (.bits b x y),t)
    | none => primary nested ts
  | ts => primary nested ts

def operator : Lexeme → Option Logical
  | .both => some .andOp
  | .word "||" => some .orOp
  | .word "??" => some .coalesce
  | _ => none

def peek : Tokens → Option Logical
  | ⟨token,_⟩:: _ => operator token
  | _ => none

def more (op : Logical) (one : Reader Formula) : Nat → Formula → Reader Formula
  | 0,_,_ => none
  | _+1,e,[] => some (e,[])
  | n+1,e,t::ts =>
    if operator t.lexeme = some op then do
      let (b,tail) ← one ts
      more op one n (.bin op e b) tail
    else some (e,t::ts)

def conjunction (one : Reader Formula) : Reader Formula := fun ts => do
  let (a,t) ← one ts
  more .andOp one 12 a t

/-- BitwiseOR operands bind tighter than all three logical operations.
Unparenthesized mixtures of coalescing and either logical op are rejected. -/
def logicalHead (one : Reader Formula) : Reader Formula := fun ts => do
  let (a,t) ← one ts
  match peek t with
    | some .coalesce => more .coalesce one 12 a t
    | _ => do
      let (l,t) ← more .andOp one 12 a t
      more .orOp (conjunction one) 12 l t

def logical (one : Reader Formula) : Reader Formula := fun ts => do
  let (e,t) ← logicalHead one ts
  guard (peek t = none)
  pure (e,t)

theorem separated {one ts e t} (ok : logical one ts = some (e,t)) : peek t = none := by
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,done,ok⟩ := unpack ok
  cases ok
  exact allowed done

def parseExpr : Nat → Reader Formula
  | 0,_ => none
  | fuel+1,ts => do
    let (c,t) ← logical (operand (parseExpr fuel)) ts
    match t with
    | ⟨.word "?",_⟩::t => do
      let (yes,t) ← parseExpr fuel t
      let (no,t) ← parseExpr fuel (← take [.colon] t)
      pure (.cond c yes no,t)
    | _ => pure (c,t)

def expr := parseExpr 9

end Read

end JsProof.Test262.ValueChoice
