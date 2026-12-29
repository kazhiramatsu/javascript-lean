import Test262JSONBigIntCounter

/-! The host-free and foreign grammars are disjoint. The latter
creates exactly one additional realm and checks every alias. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONBigInt
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def observation (other : Option String) (env : List String) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let ts ← consume [.word "JSON",.dot,.word "stringify",.lp] ts
    let (x,.rp :: .comma :: .str expected :: ts) ← expression other env ts | none
    return (.test x none (.same expected),← finish ts)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: ts => do
    let ts ← consume [.word "TypeError",.comma,.lp,.rp,.arrow,.word "JSON",.dot,.word "stringify",.lp] ts
    let (x,.rp :: ts) ← expression other env ts | none
    return (.test x none .typeError,← finish ts)
  | _ => none

def statements (other : Option String) : Nat → List String → Bool → Input → Option Program
  | 0,_,_,_ => none
  | _+1,_,seen,[] => if seen then some [] else none
  | n+1,env,seen,.word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.distinct (name::env) && other != some name)
    let (value,.semi :: ts) ← expression other env ts | none
    return .decl name value :: (← statements other n (name::env) seen ts)
  | n+1,env,seen,ts => do
    if let some (s,rest) := methodStatement other ts then
      return s :: (← statements other n env seen rest)
    if let some (s,rest) := getterStatement other ts then
      return s :: (← statements other n env seen rest)
    let (s,rest) ← observation other env ts
    return s :: (← statements other n env true rest)

def parse (ts : Runtime.Tokens) : Option Program := do
  let ts ← tokens ts
  if let .word "let" :: _ := ts then ordered ts
  else statements none 129 [] false ts

def parseForeign (ts : Runtime.Tokens) : Option Program := do
  let (name,rest) ← remote (← tokens ts)
  statements (some name) 129 [] false rest

end JsProof.Test262.JSONBigInt
