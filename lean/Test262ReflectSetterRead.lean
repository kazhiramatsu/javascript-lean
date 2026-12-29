import Test262ReflectSetterTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectSetter
open DescriptorScripts.Parser (Reader Tokens)
open ReflectData (nameOK)

def recipient : Reader (Option String)
  | .rp :: .semi :: ts => some (none,ts)
  | .comma :: .word x :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (some x,ts)
  | _ => none

def operand : Reader Operand
  | .word x :: .dot :: .word "length" :: ts => do
    guard (nameOK x)
    return (.argument x none,ts)
  | .word x :: .lb :: .decimal i :: .rb :: ts => do
    guard (nameOK x && i < 2^32-1)
    return (.argument x (some i),ts)
  | ts => do
    if let some (d,tail) := ReflectAbrupt.literal ts then return (.literal d,tail)
    let .word x :: rest := ts | none
    guard (nameOK x)
    return (.read x,rest)

def checks : Nat → Tokens → Option (List (Operand × Operand))
  | _,[] => some []
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (x,.comma :: rest) ← operand ts | none
    let (y,tail) ← operand rest
    return (x,y)::(← checks n (← ReflectData.finish tail))
  | _,_ => none

def reader (ts : Tokens) : Option Code := do
  let (prior,rest) ← declarations ts.length ts
  let ((owner,k,s),tail) ← property rest
  let (next,.word "var" :: .word x :: .gt :: .word "Reflect" :: .dot :: .word "set" :: .lp ::
    .word target :: .comma :: .text key :: .comma :: more) ← declarations tail.length tail | none
  guard (nameOK x && nameOK target && DescriptorScripts.ordinaryName key)
  let (v,last) ← ReflectAbrupt.literal more
  let (r,watch) ← recipient last
  let observations ← checks watch.length watch
  guard (!observations.isEmpty)
  return ⟨prior,owner,k,s,next,x,target,key,v,r,observations⟩

def parse (ts : Lex.Tokens) : Option (List Code) := do
  guard (restricted ts)
  return [← reader (kinds ts)]

theorem parsed (ok : parse ts = some p) :
    restricted ts = true ∧ ∃ c, reader (kinds ts) = some c ∧ p = [c] := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨c,read,done⟩ := Objects.Assign.bind_some_iff.mp more
  cases done
  exact ⟨boundary,c,read,rfl⟩

end JsProof.Test262.ReflectSetter
