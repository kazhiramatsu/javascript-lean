import Test262JSONCallbackSyntax

/-! Parse each mutation and assertion, with full consumption. Var
bindings are fresh and the lexical call environment is checked at
execution. Repeated writes use the same receiver identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONCallback
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def invocation : Reader Invocation
  | .word "JSON" :: .dot :: .word "stringify" :: .lp :: ts => do
    let (expr,ts) ← expression 32 ts
    if let .rp :: tail := ts then return ({value := expr},tail)
    let .comma :: tail := ts | none
    let (replacer,.rp :: tail) ← expression 32 tail | none
    return (⟨expr,replacer⟩,tail)
  | _ => none

def error : String → Option Goal
  | "TypeError" => some .typeError
  | "Test262Error" => some .userError
  | _ => none

def statement : Reader Statement
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.identifier name)
    let (expr,.semi :: ts) ← expression 32 ts | none
    return (.decl name expr,ts)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: ts => do
    let goal ← error name
    let ts ← consume [.comma,.word "function",.lp,.rp,.lc] ts
    let (args,.semi :: .rc :: tail) ← invocation ts | none
    return (.test args goal,← finish tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (args,.comma :: tail) ← invocation ts | none
    match tail with
    | .str value :: tail => return (.test args (.same (some value)),← finish tail)
    | .word "undefined" :: tail => return (.test args (.same none),← finish tail)
    | _ => none
  | .word name :: .dot :: .word "push" :: .lp :: ts => do
    guard (BoundInvocation.identifier name)
    let (expr,.rp :: .semi :: rest) ← expression 32 ts | none
    return (.edit name .push expr,rest)
  | .word name :: ts => do
    guard (BoundInvocation.identifier name)
    let (key,.eq :: ts) ← JSONMember.field ts | none
    let (expr,.semi :: rest) ← expression 32 ts | none
    return (.edit name (.assign key) expr,rest)
  | _ => none

def statements : Nat → List String → Bool → Input → Option Program
  | 0,_,_,_ => none
  | _+1,_,seen,[] => if seen then some [] else none
  | n+1,env,seen,ts => do
    let (s,ts) ← statement ts
    match s with
    | .decl name _ =>
      guard (!env.contains name)
      return s :: (← statements n (name::env) seen ts)
    | .edit name _ _ =>
      guard (env.contains name)
      return s :: (← statements n env seen ts)
    | .test _ _ => return s :: (← statements n env true ts)

def parse (ts : Runtime.Tokens) : Option Program := do
  statements 257 [] false (← JSONReviver.separated ts)

end JsProof.Test262.JSONCallback
