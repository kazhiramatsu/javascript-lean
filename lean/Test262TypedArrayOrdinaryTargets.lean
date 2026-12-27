import Test262TypedArrayOrdinarySyntax

/-! Descriptor and assertion operands. The only callable descriptors
are literal getters and unconditionally throwing getter or setter
bodies. All reference bases are checked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.TypedArrayOrdinary.Parser
open Objects
open TypedArrayBrands (Reader Tokens)

def arguments (s : Scope) : Reader Reference
  | .lp :: .word view :: .comma :: xs => do
    guard (view == s.view)
    argument s xs
  | _ => none

def functionBody (s : Scope) (setter : Bool) : Reader Body
  | .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
    .lp :: .rp :: .semi :: .rc :: tail => some (.raises,tail)
  | .lp :: .rp :: .lc :: .word "return" :: xs => do
    guard (!setter)
    let (value,.semi :: .rc :: rest) ← literal s xs | none
    return (.literal value,rest)
  | _ => none

def fields (s : Scope) : Reader Definition
  | .lc :: .word "value" :: .colon :: xs => do
    let (value,.rc :: rest) ← literal s xs | none
    return (.data value none,rest)
  | .lc :: .word "writable" :: .colon :: .word w :: .comma :: .word "value" :: .colon :: xs => do
    guard (w == "true" || w == "false")
    let (value,.rc :: rest) ← literal s xs | none
    return (.data value (some (w == "true")),rest)
  | .lc :: .word name :: xs => do
    guard (name == "get" || name == "set")
    let args := match xs with
      | .colon :: .word "function" :: tail => tail
      | tail => tail
    let setter := name == "set"
    let (body,.rc :: rest) ← functionBody s setter args | none
    return (.function setter body,rest)
  | _ => none

def define (s : Scope) : Reader Action
  | .word "Object" :: .dot :: .word "defineProperty" :: xs => do
    let (k,.comma :: xs) ← arguments s xs | none
    let (d,.rp :: .semi :: tail) ← fields s xs | none
    return (.property false k (.define d) (.normal .undef),tail)
  | _ => none

def operand (s : Scope) : Reader (Reference × Operation)
  | .word "Reflect" :: .dot :: .word "has" :: xs => do
    let (k,.rp :: tail) ← arguments s xs | none
    return ((k,.has),tail)
  | .word "Reflect" :: .dot :: .word "set" :: xs => do
    let (k,.comma :: xs) ← arguments s xs | none
    let (value,.rp :: tail) ← literal s xs | none
    return ((k,.put value),tail)
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: xs => do
    let (k,.rp :: xs) ← arguments s xs | none
    match xs with
    | .dot :: .word slot :: rest => return ((k,.own (← TypedArrayIndex.Parser.field slot)),rest)
    | tail => return ((k,.own .descriptor),tail)
  | .word "delete" :: xs => do
    let ((false,k),tail) ← target s xs | none
    return ((k,.erase),tail)
  | xs => do
    let ((false,k),tail) ← target s xs | none
    return ((k,.get),tail)

def message (s : Scope) : Tokens → Option Tokens
  | .rp :: .semi :: xs | .comma :: .text _ :: .rp :: .semi :: xs => some xs
  | .comma :: .text _ :: .sign false :: .word formal :: .sign false :: .text _ ::
    .rp :: .semi :: xs => if s.keyName == some formal then some xs else none
  | _ => none

def sameValue (s : Scope) : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((k,op),.comma :: xs) ← operand s xs | none
    let (expected,rest) ← literal s xs
    return (.property false k op (.normal (.primitive expected)),← message s rest)
  | _ => none

end JsProof.Test262.TypedArrayOrdinary.Parser
