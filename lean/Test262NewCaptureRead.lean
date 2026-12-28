import Test262CallInvalid
import Test262LiteralMethod

/-!
Read both scoped forms of saved references and both pre-construction error probes. Only the separate foreign-realm profile can access createRealm, and both new syntaxes in that profile must refer to the same foreign parseInt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NewCapture
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action construct Constructed collect Collected single)
open RelationOrder (Store State bind lookup write read reference key num)
open GeneratorMeta (unpack repack ascii)
open LiteralMethod (Probe)

abbrev V := Objects.Value
abbrev Tokens := Runtime.Tokens
def lex := LiteralMethod.lex

inductive Program where
  | saved (wrapped : Bool) (field arg expectX expectFoo : Nat)
  | object
  | primitive (start assigned expectRef expectArg : Nat)
  | other (arg : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.foreign : Program → Bool
  | .other _ => true
  | _ => false

namespace Read
open LiteralMethod.Read (take number text whole same close result)

def raises := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def saved (wrapped : Bool) (t : Tokens) : Option Program := do
  let t ← if wrapped then take [.word "function",.word "fn",.lp,.rp,.lc] t else some t
  let t ← take [.word "var",.word "x",.eq,.word "function",.lp,.rp,.lc,
    .word "this",.dot,.word "foo",.eq] t
  let (field,t) ← number t
  let t ← take [.semi,.rc,.semi,.word "var",.word "result",.eq,.word "new",.word "x",
    .lp,.word "x",.eq] t
  let (arg,t) ← number t
  let t ← take [.rp,.semi] t
  let (expectX,t) ← result (← take [.word "x"] (← same t))
  let (expectFoo,t) ← result (← take [.word "result",.dot,.word "foo"] (← same t))
  let t ← if wrapped then take [.rc,.word "fn",.lp,.rp,.semi] t else some t
  whole (.saved wrapped field arg expectX expectFoo) t

def objectCase (t : Tokens) : Option Program := do
  let t ← raises (← take [.word "var",.word "x",.eq,.lc,.rc,.semi] t)
  let t ← close (← take [.word "new",.word "x",.lp,.word "x",.eq,.word "Array",.rp,.semi,.rc] t)
  whole .object (← close (← take [.word "x",.comma,.word "Array"] (← same t)))

def primitive (t : Tokens) : Option Program := do
  let t ← raises (← take [.word "var",.word "ref",.semi,.word "var",.word "argz",.semi] t)
  let (x,t) ← number (← take [.word "var",.word "x",.eq] t)
  let t ← take [.semi,.word "ref",.eq,.word "x",.semi,.word "new",.word "x",.lp,.word "x",.eq] t
  let (v,t) ← number (← take [.word "function",.lp,.rp,.lc,.rc,.comma,.word "argz",.eq] t)
  let t ← close (← take [.rp,.semi,.rc] t)
  let (a,t) ← result (← take [.word "ref"] (← same t))
  let (b,t) ← result (← take [.word "argz"] (← same t))
  whole (.primitive x v a b) t

def other (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "otherParseInt",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.dot,.word "parseInt",.semi] t
  let t ← take [.word "typeof",.word "otherParseInt",.comma,.str (ascii "function")] (← same t)
  let t ← raises (← close t)
  let (n,t) ← number (← take [.word "new",.word "otherParseInt",.lp] t)
  let t ← raises (← close (← take [.rp,.semi,.rc] t))
  whole (.other n) (← close (← take [.word "new",.word "otherParseInt",.semi,.rc] t))
end Read

def parse (t : Tokens) : Option Program :=
  match t with
  | ⟨.word "function",_⟩::_ => Read.saved true t
  | ⟨.word "var",_⟩::⟨.word "ref",_⟩::_ => Read.primitive t
  | ⟨.word "var",_⟩::⟨.word "otherParseInt",_⟩::_ => Read.other t
  | _ => Read.saved false t <|> Read.objectCase t

end JsProof.Test262.NewCapture
