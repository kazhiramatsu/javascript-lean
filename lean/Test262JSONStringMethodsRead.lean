import Test262JSONMethodRead

/-! Each method has a checked binding. A restricted production may not
contain a line terminator between return, throw or arrow and its
corresponding operand. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONStringMethods
open BoundInvocation (Reader Input)
open JSONStringify (trailing)
open PrototypeGlobals (finish)
open Objects (Key)

def args : Reader Args
  | .word "JSON" :: .dot :: .word "stringify" :: .lp :: ts => do
    if let .rp :: tail := ts then return ({value := .term JSONStringValue.undef},tail)
    let (value,ts) ← expression 64 ts
    if let some tail := trailing ts then return ({value},tail)
    let .comma :: ts := ts | none
    let (replacer,ts) ← expression 64 ts
    if let some tail := trailing ts then return ({value,replacer},tail)
    let .comma :: ts := ts | none
    let (space,ts) ← expression 64 ts
    return (⟨value,replacer,space⟩,← trailing ts)
  | _ => none

def expected : Reader Want
  | .word "undefined" :: rest => some (.same none,rest)
  | .str text :: rest => some (.same (some text),rest)
  | .lb :: ts => do
    let (lines,.dot :: .word "join" :: .lp :: .str sep :: .rp :: tail) ←
      JSONReviver.names 1025 ts | none
    return (.same (some (List.intercalate sep lines)),tail)
  | ts => do
    if let some (call,tail) := args ts then return (.other call,tail)
    let .word name :: rest := ts | none
    guard (BoundInvocation.identifier name)
    return (.binding name,rest)

def thunk : Reader Args
  | .lp :: .rp :: .arrow :: ts => args ts
  | .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (a,ts) ← args ts
    match ts with
    | .rc :: rest | .semi :: .rc :: rest => return (a,rest)
    | _ => none
  | _ => none

def method : String → Option Key
  | "toString" => some Objects.Conversion.toStringKey
  | "valueOf" => some Objects.Conversion.valueOfKey
  | "toJSON" => some (.string Objects.JSONWrite.field)
  | _ => none

def statement : Reader Statement
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let (expr,.semi :: rest) ← expression 64 ts | none
    return (.declare name expr,rest)
  | .word "function" :: .word name :: ts => do
    guard (BoundInvocation.identifier name)
    let (code,rest) ← parameters ts
    return (.declare name (.fn code),rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (a,.comma :: rest) ← args ts | none
    let (want,ts) ← expected rest
    return (.test a want,← finish ts)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma :: ts => do
    let expected ← match kind with
      | "Test262Error" => some Want.userError
      | "TypeError" => some Want.typeError
      | _ => none
    let (a,rest) ← thunk ts
    return (.test a expected,← finish rest)
  | .word name :: .dot :: .word k :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let (code,.semi :: rest) ← function ts | none
    return (.override name (← method k) code,rest)
  | _ => none

def statements : Nat → List String → Bool → Input → Option Program
  | 0,_,_,_ => none
  | _+1,_,seen,[] => if seen then some [] else none
  | n+1,names,seen,ts => do
    let (st,rest) ← statement ts
    let tail ← match st with
      | .declare name _ => do
        guard (!names.contains name)
        statements n (name::names) seen rest
      | .override .. => statements n names seen rest
      | .test .. => statements n names true rest
    return st::tail

def parse (tokens : Runtime.Tokens) : Option Program := do
  guard (tokens.all fun t => !(t.line && decide (t.lexeme = .arrow)))
  statements 257 [] false (← JSONReviver.separated tokens)

end JsProof.Test262.JSONStringMethods
