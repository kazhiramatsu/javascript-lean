import Test262OperatorBoxesInput
import Test262NumeralLex
import Test262AsyncFromSyncSyntax

/-!
Tokenize numeric constants and restricted wrappers. Numeric Array arguments are empty or a list of two to eight values. An immediately preceding local declaration can introduce methods with explicit bodies, including returns of fresh objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxes
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key flag str num)
open BinaryScript (State World record Step Closure Delivery)
open GeneratorMeta (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)

namespace Lex

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '=' :: '=' :: t => some (.symbol (.word "!=="),t)
  | '/', '/' :: _ | '/', '*' :: _ => Runtime.Lex.read false line c cs
  | '/', '=' :: _ => none
  | '/', t => some (.symbol (.word "/"),t)
  | _,_ => Runtime.Lex.read false line c cs

abbrev scan := Numeral.Scanner.Stream.scan read
abbrev Scanned := Numeral.Scanner.Stream.Scanned read
end Lex

def lex (s : String) : JsProof.Result Tokens :=
  match Lex.scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "operator-boxes" "unsupported constructor test token"

theorem scanned (h : lex s = .ok ts) : Lex.Scanned false (bytes s) ts := by
  unfold lex at h
  split at h
  next seen => cases h; exact Numeral.Scanner.Stream.sound seen
  next => cases h

namespace Read

def numeric : Tokens → Option (Number × Tokens)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "POSITIVE_INFINITY",_⟩::t => some (.posInfinity,t)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word "NEGATIVE_INFINITY",_⟩::t => some (.negInfinity,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => some ((Number.ofNat n).negate,t)
  | ⟨.plus,_⟩::⟨.number n,_⟩::t
  | ⟨.number n,_⟩::t => some (.ofNat n,t)
  | _ => none

def argument : Tokens → Option (V × Tokens)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.primitive .null,t)
  | ⟨.word "true",_⟩::t => some (flag true,t)
  | ⟨.word "false",_⟩::t => some (flag false,t)
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | t => do
    let (n,t) ← numeric t
    pure (.primitive (.number n),t)

def single : Tokens → Option (Option V × Tokens)
  | ⟨.rp,_⟩::t => some (none,t)
  | ts => do
    let (x,t) ← argument ts
    pure (some x,← take [.rp] t)

def more : Nat → Tokens → Option (List V × Tokens)
  | _,⟨.rp,_⟩::t => some ([],t)
  | n+1,⟨.comma,_⟩::t => do
    let (x,t) ← numeric t
    let (xs,t) ← more n t
    pure (.primitive (.number x)::xs,t)
  | _,_ => none

def array : Tokens → Option (Input × Tokens)
  | ⟨.rp,_⟩::t => some (.array [],t)
  | ts => do
    let (n,t) ← numeric ts
    let (xs,t) ← more 7 t
    guard (!xs.isEmpty)
    pure (.array (.primitive (.number n)::xs),t)

def ctor (ts : Tokens) : Option (Input × Tokens) := do
  let t ← take [.word "new"] ts
  match t with
  | ⟨.word "Array",_⟩::⟨.lp,_⟩::u => array u
  | ⟨.word "Number",_⟩::⟨.lp,_⟩::u => do
    let (x,u) ← single u
    pure (.wrapper .number x,u)
  | ⟨.word "Boolean",_⟩::⟨.lp,_⟩::u => do
    let (x,u) ← single u
    pure (.wrapper .boolean x,u)
  | _ => none

def callback (ts : Tokens) : Option (Delivery × Tokens) := do
  let t ← start "return" (← take [.colon,.word "function",.lp,.rp,.lc] ts)
  let (body,t) ← match t with
    | ⟨.lc,_⟩::⟨.rc,_⟩::tail => pure (Delivery.emptyObject,tail)
    | _ => do
      let (v,tail) ← argument t
      pure (Delivery.value v,tail)
  pure (body,← take [.rc] (← finish t))

def maybe (name : String) (ts : Tokens) : Option (Option Delivery × Tokens) := do
  match take [.comma,.word name] ts with
  | none => pure (none,ts)
  | some t =>
    let (d,t) ← callback t
    pure (some d,t)

def declaration (ts : Tokens) : Option (Option (String × Methods) × Tokens) := do
  match ts with
  | ⟨.word "var",_⟩::⟨.word x,_⟩::t =>
    guard (["myobj1","myobj2","myobj3","myobj4","myobj5"].contains x)
    let ⟨.word label,_⟩::t ← take [.eq,.lc] t | none
    guard (label == "toNumber" || label == "ToNumber")
    let (unused,t) ← callback t
    let (text,t) ← maybe "toString" t
    let (value,t) ← maybe "valueOf" t
    pure (some (x,⟨label == "ToNumber",unused,text,value⟩),← take [.rc,.semi] t)
  | _ => pure (none,ts)

abbrev Binding := Option (String × Methods)

def subject (decl : Binding) (ts : Tokens) : Option (Input × Tokens) := do
  match decl with
  | none => ctor ts
  | some (name,m) => pure (.localObject name m,← take [.word name] ts)

end Read

end JsProof.Test262.OperatorBoxes
