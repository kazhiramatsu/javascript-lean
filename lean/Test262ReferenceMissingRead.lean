import Test262ReferenceMissingRun

/-!
The reader consumes the entire callback, including the unreachable assignment. The two separate catches inspect the thrown objects with instanceof. Diagnostic suffixes cannot supply new executable statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceMissing
open Values (Text)
open GeneratorMeta (V key ascii str num fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open EvalResult (Site Engine)
open AnnexProperty (allowed permit)

open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)

abbrev Tokens := RelationOrder.Tokens

def lex := RelationOrder.lex

namespace Read

def cause : Tokens → Option (ErrorKind × Tokens)
  | .standard ⟨.word "ReferenceError",_⟩::t => some (.reference,t)
  | .standard ⟨.word "Test262Error",_⟩::t => some (.harness,t)
  | _ => none

def throwing (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  noLine t
  take [.word "new",.word "Test262Error",.lp] t

def assignment := take [.word "b",.eq,.number 11,.semi]

theorem innerSyntax : ∃ ts, lex inner = .ok ts ∧
    take [.word "_8_7_2_1",.eq,.number 11,.semi] ts = some [] :=
  ⟨_,rfl,rfl⟩

def body : Tokens → Option (Body × Tokens)
  | .standard ⟨.word "eval",_⟩::t => do
    pure (.dynamic,← take [.lp,.str (ascii inner),.rp,.semi] t)
  | .standard ⟨.word "typeof",_⟩::t => do
    pure (.property,← take [.word "x",.dot,.word "x",.semi] t)
  | .standard ⟨.word "throw",line⟩::t => do
    let t ← throwing (.standard ⟨.word "throw",line⟩::t)
    pure (.earlier,← assignment (← take [.rp,.semi] t))
  | t => do pure (.direct,← assignment t)

def assertion (ts : Tokens) : Option (Program × Tokens) := do
  let (ctor,t) ← cause (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let (action,t) ← body (← take [.comma,.word "function",.lp,.rp,.lc] t)
  pure (.attempt ctor action,← take [.rc,.rp,.semi] t)

def access (computed : Bool) :=
  if computed then take [.word "object",.lb,.number 1,.rb]
  else take [.word "object",.dot,.word "prop"]

def fail (computed caught : Bool) (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← throwing ts)
  let t ← take [.plus,.lp] t
  let t ← if caught then take [.word "e"] t else access computed t
  take [.rp,.rp,.semi] t

def attempt (computed : Bool) (ts : Tokens) : Option Tokens := do
  let t ← access computed (← take [.word "try",.lc] ts)
  let t ← fail computed false (← take [.semi] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,
    .word "e",.word "instanceof",.word "ReferenceError",.rp] t
  let t ← fail computed true (← take [.word "true",.rp,.lc] (← notEqual t))
  take [.rc,.rc] t

def script : Tokens → Option (Program × Tokens)
  | .standard ⟨.word "try",line⟩::ts => do
    let t ← attempt true (.standard ⟨.word "try",line⟩::ts)
    pure (.catches,← attempt false t)
  | ts => assertion ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,seen,ok⟩ := unpack ok
    cases t <;> cases ok
    exact seen
  · intro seen
    exact repack seen rfl

end JsProof.Test262.ReferenceMissing
