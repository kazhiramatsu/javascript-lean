import Test262ObjectCreateLoop
import Test262ObjectBoxEffects

/-!
Object construction followed by helper checks or order observations.
The inequality operator is one contiguous token. A comment or whitespace
between the punctuators cannot become a strict inequality.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if digit c then
      let (tokens,tail) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line tokens (← scan fuel false tail)
    if let ('!','='::'='::tail) := (c,cs) then
      return ⟨.word "!==",line⟩ :: (← scan fuel false tail)
    let (p,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel p.after tail
    return p.emit line more

def lexAll (text : String) : Result Tokens :=
  match scan (text.utf8ByteSize+1) false (bytes text) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported creation observer token"

inductive Loop where
  | save (buffer : String)
  | compare (buffer index : String) (expected : Bool)
  deriving Repr, Lean.ToExpr

inductive Command where
  | ordinary (cmd : ObjectCreate.Command)
  | branch (cond : ObjectCreate.Expr) (dest : String) (value : Bool)
  | loop (variableName obj : String) (body : Loop)
  | verify (obj : String) (field : Text) (enumerable configurable : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def Command.declaration : Command → Option ObjectCreate.Command
  | .ordinary c => some c
  | .loop x .. => some (.declare x (.literal .undef))
  | .branch .. | .verify .. => none

def Command.checksOrder : Command → Bool
  | .loop _ _ (.compare ..) => true
  | _ => false

def Command.needsHelper : Command → Bool
  | .verify .. => true
  | _ => false

def Command.creates : Command → Bool
  | .ordinary (.create ..) => true
  | _ => false

def Program.relevant (helper : Bool) (p : Program) : Bool :=
  p.commands.any Command.creates && (p.commands.any Command.needsHelper == helper) &&
    (helper || p.commands.any Command.checksOrder)
end JsProof.Test262.ObjectCreateTail
