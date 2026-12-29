import Test262JSONStringExpr

/-! Read every Script statement. Require at least one assertion and
one unambiguous binding per declared name. A callback in assert.throws
can only make the observed call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.JSONStringify
open BoundInvocation (Reader Input)
open JSONStringValue (Term)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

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

def target : Reader Property
  | .lb :: .word name :: .rb :: rest => do
    guard (BoundInvocation.identifier name)
    return (.symbol name,rest)
  | ts => do
    let (k,rest) ← JSONMember.field ts
    guard (k != .string (GeneratorMeta.ascii "__proto__"))
    return (.field k,rest)

def thunk : Reader Args
  | .lp :: .rp :: .arrow :: ts => args ts
  | .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (a,ts) ← args ts
    match ts with
    | .rc :: rest | .semi :: .rc :: rest => return (a,rest)
    | _ => none
  | _ => none

def statement : Reader Statement
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let (expr,.semi :: rest) ← term 64 ts | none
    return (.bind name expr,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (a,.comma :: rest) ← args ts | none
    let (want,ts) ← expected rest
    return (.test a want,← finish ts)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma :: ts => do
    let (a,rest) ← thunk ts
    return (.test a .typeError,← finish rest)
  | .word name :: ts => do
    guard (BoundInvocation.identifier name)
    let (prop,.eq :: ts) ← target ts | none
    let (expr,.semi :: rest) ← term 64 ts | none
    return (.update name prop expr,rest)
  | _ => none

def statements : Nat → List String → Bool → Input → Option Program
  | 0,_,_,_ => none
  | _+1,_,seen,[] => if seen then some [] else none
  | n+1,names,seen,ts => do
    let (st,rest) ← statement ts
    let tail ← match st with
      | .bind name _ => do
        guard (!names.contains name)
        statements n (name::names) seen rest
      | .update .. => statements n names seen rest
      | .test .. => statements n names true rest
    return st::tail

def parse (tokens : Runtime.Tokens) : Option Program := do
  guard (tokens.all fun t => !(t.line && decide (t.lexeme = .arrow)))
  statements 257 [] false (NumberRange.separated tokens)

end JsProof.Test262.JSONStringify
