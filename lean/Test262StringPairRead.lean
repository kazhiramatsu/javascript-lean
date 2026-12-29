import Test262StringPairRun
import Test262AsyncFromSyncSyntax
import Test262NumeralLex

/-!
Keep multi-character operators contiguous, line boundaries after throw and all argument positions. Only syntax-checked Test262Error diagnostics occur on the branch whose condition must be false. Script bindings are drawn from a fixed list of fresh names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPair
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (ObjectId Key)
open StringScripts (World getter)
open StringCreation (strictText typeName realm)

abbrev Tokens := Runtime.Tokens
open AsyncFromSync (take textToken)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '!','='::'='::more => some (.symbol (.word "!=="),more)
  | '!','='::more => some (.symbol (.word "!="),more)
  | '=','='::'='::more => some (.symbol .same,more)
  | '=','='::more => some (.symbol (.word "=="),more)
  | _,_ => Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported String comparison token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

namespace Read

def binder : Tokens → Option (String × Tokens)
  | ⟨.word x,_⟩::t => do
    guard (["__str","__str__","str__","__delete","str","strObj","strObj_"].contains x)
    pure (x,t)
  | _ => none

def init : Tokens → Option (Init × Tokens)
  | ⟨.str s,_⟩::⟨.plus,_⟩::⟨.str u,_⟩::t => some (.concat s u,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "new",_⟩::⟨.word "String",_⟩::t => match t with
    | ⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::u => some (.construct (some s),u)
    | ⟨.lp,_⟩::⟨.rp,_⟩::u => some (.construct none,u)
    | _ => some (.construct none,t)
  | _ => none

def reference (t : Tokens) : Option (Operand × Tokens) := do
  let (x,t) ← binder t
  match t with
  | ⟨.dot,_⟩::⟨.word k,_⟩::u =>
    guard (k = "length" ∨ k = "constructor")
    pure (.access x k,u)
  | _ => pure (.name x,t)

def operand : Tokens → Option (Operand × Tokens)
  | ⟨.word "typeof",_⟩::t => do
    let (x,t) ← binder t
    pure (.kind x,t)
  | ⟨.word "String",_⟩::t => some (.global,t)
  | ⟨.str s,_⟩::t => some (.literal s,t)
  | ⟨.number n,_⟩::t => some (.count n,t)
  | t => reference t

def comparison : Tokens → Option (Comparison × Tokens)
  | ⟨.same,_⟩::t => some (.strict false,t)
  | ⟨.word "!==",_⟩::t => some (.strict true,t)
  | ⟨.word "!=",_⟩::t => some (.loose,t)
  | ⟨.word "==",_⟩::t => some (.differentStrings,t)
  | _ => none

def permitted : Operand → Comparison → Operand → Bool
  | .name _,.loose,.name _ => true
  | .kind _,.differentStrings,.kind _ => true
  | _,.strict _,_ => true
  | _,_,_ => false

def suffix : Tokens → Option Tokens
  | ⟨.plus,_⟩::⟨.lp,_⟩::t => do
    let (_,t) ← reference t
    take [.rp] t
  | t => some t

def diagnostic (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "throw"] ts
  let t ← take [.word "new",.word "Test262Error",.lp] (← AsyncFromSync.tight t)
  let (_,t) ← textToken t
  let t ← take [.rp,.semi,.rc] (← suffix t)
  match t with
  | ⟨.semi,_⟩::u => pure u
  | _ => pure t

def statement : Tokens → Option (Statement × Tokens)
  | ⟨.word "var",_⟩::t => do
    let (x,t) ← binder t
    let (rhs,t) ← init (← take [.eq] t)
    pure (.declare x rhs,← take [.semi] t)
  | ⟨.word "if",_⟩::⟨.lp,_⟩::t => do
    let (left,t) ← operand t
    let (op,t) ← comparison t
    let (right,t) ← operand t
    guard (permitted left op right)
    pure (.ensure left op right,← diagnostic t)
  | _ => none

def program : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (first,t) ← statement t
    pure (first::(← program fuel t))

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.program 40 ts
  guard (!p.isEmpty)
  pure p

end JsProof.Test262.StringPair
