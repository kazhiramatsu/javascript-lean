import ObjectCallConstruct
import Test262RelationOrder
import Test262GeneratorMetaSyntax

/-!
Try body, unreachable fallback diagnostics and catch guards, with complete Script consumption. A nested new Number(1) is a value-producing expression and can in turn be called or appear after a second new. Missing parentheses on new denote an empty argument list. All wrapper arguments are already of the constructor's primitive type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallInvalid
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action dispatch single collect)
open RelationOrder (Store State)
open GeneratorMeta (unpack repack)

abbrev V := Objects.Value
abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

inductive Subject where
  | varX | literal (v : Datum) | global | math
  | box (constructorName : String) (v : Datum)
  | badInitializer
  deriving Repr, DecidableEq, Lean.ToExpr

structure Expression where
  construct : Bool
  subject : Subject
  actual : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

structure Attempt where
  init : Option Subject
  expr : Expression
  errorName : String
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Program := List Attempt

namespace Read
open ComputedReserved.Read (take)
open RelationOrder.Read (literal string noLine word notEqual)

def boxedType (name : String) (v : Datum) : Bool :=
  match name,v with
  | "Boolean",.flag _ | "Number",.number _ | "String",.text _ => true
  | _,_ => false

def subject (ts : Tokens) : Option (Subject × Tokens) := do
  match ts with
  | .standard ⟨.word "x",_⟩::t => some (.varX,t)
  | .standard ⟨.word "this",_⟩::t => some (.global,t)
  | .standard ⟨.word "Math",_⟩::t => some (.math,t)
  | .standard ⟨.word "new",_⟩::t =>
    let (name,t) ← word t
    let t ← take [.lp] t
    if name = "Math" then pure (.badInitializer,← take [.rp] t)
    else
      let (v,t) ← literal t
      guard (boxedType name v)
      pure (.box name v,← take [.rp] t)
  | .standard ⟨.word "void",_⟩::_ => none
  | _ =>
    let (v,t) ← literal ts
    pure (.literal v,t)

def values : Nat → Tokens → Option (List Nat × Tokens)
  | _+1,.standard ⟨.rp,_⟩::t => some ([],t)
  | n+1,.standard ⟨.number i,_⟩::t => do
    match t with
    | .standard ⟨.comma,_⟩::t =>
      let (args,t) ← values n t
      pure (i::args,t)
    | _ => pure ([i],← take [.rp] t)
  | _,_ => none

def args (t : Tokens) : Option (List Nat × Tokens) := do
  values t.length (← take [.lp] t)

def call (t : Tokens) : Option (Expression × Tokens) := do
  let (x,t) ← subject t
  let (vs,t) ← args t
  pure (⟨false,x,vs⟩,t)

def construct (t : Tokens) : Option (Expression × Tokens) := do
  let (x,t) ← subject (← take [.word "new"] t)
  let (vs,t) ← match t with
    | .standard ⟨.lp,_⟩::_ => args t
    | _ => some ([],t)
  pure (⟨true,x,vs⟩,t)

def expression (t : Tokens) := call t <|> construct t

def braced : Tokens → Option Tokens
  | .standard ⟨.rc,_⟩::t => some t
  | t => take [.semi,.rc] t

def failure (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] t
  noLine t
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  let t ← match t with
    | .standard ⟨.plus,_⟩::t => do
      let t ← take [.lp] t
      let t ← match t with
        | .standard ⟨.word "e",_⟩::t => some t
        | _ => do pure (← expression t).2
      take [.rp] t
    | _ => some t
  braced (← take [.rp] t)

def attempt (t : Tokens) : Option (Attempt × Tokens) := do
  let t ← take [.word "try",.lc] t
  let (init,t) ← match t with
    | .standard ⟨.word "var",_⟩::t => do
      let (x,t) ← subject (← take [.word "x",.eq] t)
      pure (some x,← take [.semi] t)
    | _ => some (none,t)
  let (expr,t) ← expression t
  let t ← failure (← take [.semi] t)
  let t ← take [.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,.word "e",
    .word "instanceof"] t
  let (kind,t) ← word t
  guard (kind = "TypeError" ∨ kind = "ReferenceError")
  let t ← notEqual (← take [.rp] t)
  let t ← failure (← take [.word "true",.rp,.lc] t)
  pure (⟨init,expr,kind⟩,← take [.rc] t)

def attempts : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← attempt t
    pure (x::(← attempts n t))
end Read

def parse (t : Tokens) : Option Program := do
  guard (!t.isEmpty)
  Read.attempts t.length t

end JsProof.Test262.CallInvalid
