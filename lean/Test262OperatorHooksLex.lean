import Test262OperatorHooksStore
import Test262OperatorHooksRun
import Test262NumeralLex

/-!
The scanner preserves line information. The additional operators are maximal contiguous tokens. Methods have no parameters and exactly one restricted statement including ASI.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

namespace Lex
open JsProof.Test262.Runtime.Lex (Part)

def read (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '!', '='::'='::t => some (.symbol (.word "!=="),t)
  | '~',t => some (.symbol (.word "~"),t)
  | '>','>'::'>'::'='::_ | '>','>'::'='::_ => none
  | '>','>'::'>'::t => some (.symbol (.word ">>>"),t)
  | '>','>'::t => some (.symbol (.word ">>"),t)
  | _,_ => Runtime.Lex.read false line c cs

abbrev scan := Numeral.Scanner.Stream.scan read
abbrev Scanned := Numeral.Scanner.Stream.Scanned read

end Lex

def lex (s : String) : JsProof.Result Tokens :=
  match Lex.scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "operator-hooks" "unsupported conversion token"

theorem scanned (h : lex s = .ok ts) : Lex.Scanned false (bytes s) ts := by
  unfold lex at h
  split at h
  next seen => cases h; exact Numeral.Scanner.Stream.sound seen
  next => cases h

namespace Read

def integer (ts : Tokens) : Option (Number × Tokens) := do
  let (neg,t) := match ts with
    | ⟨.minus,_⟩::t => (true,t)
    | _ => (false,ts)
  let (n,t) ← numberToken t
  guard (n ≤ 2^53)
  let value := Number.ofNat n
  pure ((if neg then value.negate else value),t)

def reply : Tokens → Option (Reply × Tokens)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.fresh,t)
  | ts => do
    let (n,t) ← integer ts
    pure (.atom (.numeric n),t)

def callback (ts : Tokens) : Option (Reply × Tokens) := do
  let t ← take [.colon,.word "function",.lp,.rp,.lc] ts
  let (r,t) ← match t with
    | ⟨.word "throw",_⟩::_ => do
      let (s,t) ← textToken (← start "throw" t)
      pure (Reply.atom (.raises s),t)
    | _ => do reply (← start "return" t)
  pure (r,← take [.rc] (← finish t))

def literal (ts : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.lc] ts
  match t with
  | ⟨.word "valueOf",_⟩::t =>
    let (r,t) ← callback t
    let (other,t) ← match t with
      | ⟨.comma,_⟩::⟨.word "toString",_⟩::t => do
        let (second,t) ← callback t
        pure (some second,t)
      | _ => pure (none,t)
    let t ← take [.rc] t
    match r,other with
    | .atom p,_ => some (.direct p other,t)
    | .fresh,some y => some (.both y,t)
    | .fresh,none => none
  | ⟨.word "toString",_⟩::t =>
    let (r,t) ← callback t
    pure (.fallback r,← take [.rc] t)
  | _ => none

def shift : Tokens → Option (Bool × Tokens)
  | ⟨.word ">>",_⟩::t => some (false,t)
  | ⟨.word ">>>",_⟩::t => some (true,t)
  | _ => none

def unop : Tokens → Option (Mode × Tokens)
  | ⟨.word "~",_⟩::t => some (.unary .complement,t)
  | ⟨.plus,_⟩::t => some (.unary .plus,t)
  | ⟨.minus,_⟩::t => some (.unary .minus,t)
  | ⟨.bang,_⟩::t => some (.logical,t)
  | _ => none

def namedShift (o : Literal) (ts : Tokens) : Option (Literal × Mode × Tokens) := do
  let (us,t) ← shift (← take [.word "object"] ts)
  let (n,t) ← integer t
  pure (o,.shift true us true n,t)

def expr (binding : Option Literal) (ts : Tokens) : Option (Literal × Mode × Tokens) := do
  match binding,ts with
  | some o,⟨.lp,_⟩::t =>
    let (lit,m,t) ← namedShift o t
    pure (lit,m,← take [.rp] t)
  | some o,⟨.word "object",_⟩::_ => namedShift o ts
  | some o,t =>
    let (m,t) ← unop t
    pure (o,m,← take [.word "object"] t)
  | none,⟨.lc,_⟩::_ =>
    let (o,t) ← literal ts
    let (us,t) ← shift t
    let (n,t) ← integer t
    pure (o,.shift false us true n,t)
  | none,t =>
    let (n,t) ← integer t
    let (us,t) ← shift t
    let (o,t) ← literal t
    pure (o,.shift false us false n,t)

end Read

end JsProof.Test262.OperatorHooks
