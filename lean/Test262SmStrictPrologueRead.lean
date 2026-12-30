import Test262SmStrictLegacyMode

/-!
Read the two complete assertion forms. Bind helper strings and message arguments separately. The concatenation uses the cooked UTF-16 values of the source fragments. Preserve the raw legacy/delimiter tags of the last source-level declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPrologue
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictLegacy (Sequence Atom Admissible Decoded decoded_iff)

abbrev lex := SmScanner.lex SmStrictLegacy.scheme

inductive Route where
  | direct | construct
  deriving Lean.ToExpr, Repr, DecidableEq

structure Probe where
  route : Route
  code : Text
  message : Text
  deriving Lean.ToExpr, Repr

structure Labels where
  numeral : Text
  octal : Text
  decimal : Text
  deriving Lean.ToExpr, Repr

structure Frame where
  before : Text
  after : Text
  deriving Lean.ToExpr, Repr

structure Controls where
  first : Text
  second : Text
  third : Sequence
  deriving Lean.ToExpr, Repr

structure Program where
  probes : List Probe
  controls : Option Controls
  deriving Lean.ToExpr, Repr

def raises : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma]

def literalName := "JSMSG_DEPRECATED_OCTAL_LITERAL"
def octalName := "JSMSG_DEPRECATED_OCTAL_ESCAPE"
def decimalName := "JSMSG_DEPRECATED_EIGHT_OR_NINE_ESCAPE"

def label (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← textToken (← take [.word "var",.word name,.eq] ts)
  pure (v,← finish t)

def resolve (x : Labels) : Tokens → Option (Text × Tokens)
  | ⟨.word id,_⟩::ts =>
    if id == literalName then some (x.numeral,ts)
    else if id == octalName then some (x.octal,ts)
    else if id == decimalName then some (x.decimal,ts)
    else none
  | _ => none

def frame (f : String) (ts : Tokens) : Option (Frame × Tokens) := do
  let t ← take [.word "function",.word f,.lp,.word "val",.comma,.word "msg",.rp,.lc] ts
  let t ← take [.lp,.rp] (← take raises t)
  let (a,t) ← textToken (← take [.arrow,.word "eval",.lp] (← tight t))
  let (b,t) ← textToken (← take [.plus,.word "val",.plus] t)
  let t ← finish (← take [.rp,.comma,.word "msg",.rp] t)
  pure (⟨a,b⟩,← take [.rc] t)

def call (x : Labels) (f : String) (k : Frame) (ts : Tokens) : Option (Probe × Tokens) := do
  let (v,t) ← textToken (← take [.word f,.lp] ts)
  let (msg,t) ← resolve x (← take [.comma] t)
  pure (⟨.direct,k.before ++ v ++ k.after,msg⟩,← finish (← take [.rp] t))

def many (read : Tokens → Option (Probe × Tokens)) : Nat → Tokens → Option (List Probe × Tokens)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (q,t) ← read ts
    let (qs,t) ← many read n t
    pure (q::qs,t)

def helpers (ts : Tokens) : Option Program := do
  let (a,t) ← label literalName ts
  let (b,t) ← label octalName t
  let (c,t) ← label decimalName t
  let x : Labels := ⟨a,b,c⟩
  let (p,t) ← frame "checkPrologue" t
  let (front,t) ← many (call x "checkPrologue" p) 3 t
  let (s,t) ← frame "checkAfter" t
  let (back,[]) ← many (call x "checkAfter" s) 4 t | none
  pure ⟨front ++ back,none⟩

def invoke (r : Route) (ts : Tokens) : Option (Text × Tokens) := do
  let id := match r with | .direct => "eval" | .construct => "Function"
  let (s,t) ← textToken (← take [.word id,.lp] ts)
  pure (s,← finish (← take [.rp] t))

def assertion (r : Route) (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "function",.lp,.rp,.lc] (← take raises ts)
  let (s,t) ← invoke r t
  let (message,t) ← textToken (← take [.rc,.comma] t)
  pure (⟨r,s,message⟩,← finish (← take [.rp] t))

def explicit (ts : Tokens) : Option Program := do
  let (a,t) ← assertion .direct ts
  let (b,t) ← assertion .construct t
  let (c,t) ← assertion .direct t
  let (d,t) ← assertion .construct t
  let (first,t) ← invoke .direct t
  let (second,t) ← invoke .construct t
  let third ← SmStrictLegacy.sequence t
  pure ⟨[a,b,c,d],some ⟨first,second,third⟩⟩

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩::_ => helpers ts
  | _ => explicit ts

end JsProof.Test262.SmStrictPrologue
