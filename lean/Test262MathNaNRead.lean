import Test262MathNaNValues
import Test262MathNaNLex

/-!
Recognize a pair traversal of all seven values and, for each extreme, a triple traversal over their Cartesian product. Comments and whitespace are allowed. Index variables, loop bounds, signed constants, every assignment, every diagnostic operand and the loop exit are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects
open MathGather (values)

open JsProof.Test262.Runtime (Lexeme)
def ascii (s : String) : Text := (JsProof.bytes s).map Char.toNat

structure Program where
  kind : Operation
  entries : Table
  deriving Repr, Lean.ToExpr

namespace Read

def single (name : String) :=
  take (assertion ++ [.word "Math",.dot,.word name,.lp,.word "NaN",.rp,
    .comma,.word "NaN",.comma,.str (ascii "NaN"),.rp,.semi])

def kind (ts : Tokens) : Option (Operation × Tokens) := do
  if let some t := single "min" ts then return (.extreme false,t)
  if let some t := single "max" ts then return (.extreme true,t)
  return (.angle,ts)

def table (ts : Tokens) : Option (Table × Tokens) := do
  let (a,t) ← write "vals" 0 (← arrayDecl "vals" ts)
  let (b,t) ← write "vals" 1 t
  let (c,t) ← write "vals" 2 t
  let (d,t) ← write "vals" 3 t
  let (e,t) ← write "vals" 4 t
  let (f,t) ← write "vals" 5 t
  let (g,t) ← write "vals" 6 t
  let t ← take [.word "var",.word "valnum",.eq,.number 7,.semi] t
  return (⟨a,b,c,d,e,f,g⟩,t)

def reference (name : String) (k : Lexeme) : Words := [.word name,.lb,k,.rb]
def arg (i : Nat) := reference "args" (.number i)
def inner (loop : String) (ts : Tokens) : Option Tokens := do
  let ⟨.less,_⟩::t ← take [.word "for",.lp,.word "var",.word loop,.eq,.number 0,.semi,.word loop] ts
    | none
  advance loop (← take [.word "valnum",.semi] t)

def outer (inclusive : Bool) (limit : Nat) (ts : Tokens) : Option Tokens := do
  let ⟨comparison,_⟩::t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i"] ts
    | none
  match comparison,inclusive with
  | .less,false | .lessEqual,true => pure ()
  | _,_ => none
  let t ← advance "i" (← take [.number limit,.semi] t)
  take (reference "args" (.word "i") ++ [.eq,.word "NaN",.semi]) t

def test (op : Operation) (three : Bool) :=
  let args := arg 0 ++ [.comma] ++ arg 1 ++ if three then [.comma] ++ arg 2 else []
  let head := if op = .angle then "(" else op.name ++ "("
  let sep : Words := [.plus,.str (ascii ", "),.plus]
  let print := arg 0 ++ sep ++ arg 1 ++ if three then sep ++ arg 2 else []
  take (assertion ++ [.word "Math",.dot,.word op.name,.lp] ++ args ++
    [.rp,.comma,.word "NaN",.comma,.str (ascii head),.plus] ++ print ++
    [.plus,.str (ascii ")"),.rp,.semi])

def pairLoop (op : Operation) (ts : Tokens) : Option Tokens := do
  let t ← arrayDecl "args" ts
  let t ← if op = .angle then outer false 2 t else outer true 1 t
  let t ← inner "j" t
  let t ← take ([.word "args",.lb,.number 1,.minus,.word "i",.rb,.eq] ++
    reference "vals" (.word "j") ++ [.semi]) t
  take [.rc,.rc] (← test op false t)

def setOther (key source : String) :=
  take (reference "args" (.word key) ++ [.eq] ++ reference "vals" (.word source) ++ [.semi])

def branch (i : Nat) (name : String) (slot : Nat) :=
  take [.word "if",.lp,.word "i",.same,.number i,.rp,.lc,
    .word name,.eq,.number slot,.semi,.rc]

def tripleLoop (g : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "k",.eq,.number 1,.semi,
    .word "var",.word "l",.eq,.number 2,.semi] ts
  let t ← outer true 2 t
  let t ← branch 1 "k" 0 t
  let t ← branch 2 "l" 1 (← take [.word "else"] t)
  let t ← inner "jj" (← inner "j" t)
  let t ← setOther "l" "jj" (← setOther "k" "j" t)
  take [.rc,.rc,.rc] (← test (.extreme g) true t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (op,t) ← Read.kind ts
  let (data,t) ← Read.table t
  let t ← Read.pairLoop op t
  let tail ← match op with
    | .angle => pure t
    | .extreme g => Read.tripleLoop g t
  let [] := tail | none
  return ⟨op,data⟩

def approved (p : Program) := printable p.entries.vector

def Runs (p : Program) :=
  Populated p.entries ∧ Batch p.kind p.entries.a p.entries.tail ∧ PrintableList p.entries.vector

theorem approved_iff : approved p = true ↔ Runs p :=
  ⟨fun ok => ⟨populated _,batch _ _ _,printable_iff.mp ok⟩,fun ok => printable_iff.mpr ok.2.2⟩

end JsProof.Test262.MathNaN
