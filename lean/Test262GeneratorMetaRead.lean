import Test262GeneratorMetaTerms

/-!
Read complete Script statements and assertion callbacks. A return
operand and an arrow token cannot follow a line terminator. Local names
in an exceptional construction must bind the actual selected objects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

namespace Read

def restricted (ts : Tokens) : Option (String × Tokens) := do
  let (field,tail) ← word (← take [.dot] ts)
  guard (field == "caller" || field == "arguments")
  return (field,tail)

def trial (ts : Tokens) : Option (Trial × Tokens) := do
  if let some tail := take [.word "return"] ts then
    guard (!tail.head?.any (fun t => t.line))
    let (x,tail) ← name tail
    let (field,tail) ← restricted tail
    return (.restricted x field false,← close tail)
  let (localVar,ts) ← match take [.word "var"] ts with
    | none => some (none,ts)
    | some t => do
      let (x,t) ← name t
      pure (some x,← take [.eq] t)
  if let some tail := take [.word "new"] ts then
    let (x,tail) ← name tail
    guard (localVar != some x)
    let (args,tail) ← arguments 16 (← take [.lp] tail)
    return (.construct x args localVar,← close tail)
  guard localVar.isNone
  let (x,ts) ← name ts
  if let some tail := take [.lp,.rp] ts then
    return (.noncallable x,← close tail)
  if let some (field,tail) := restricted ts then
    return (.restricted x field true,← close (← take [.eq,.lc,.rc] tail))
  let (m,ts) ← method (← take [.dot] ts)
  let (recv,ts) ← readTerm (← take [.dot,.word "call",.lp] ts)
  let (arg,ts) ← match take [.comma] ts with
    | none => some (none,ts)
    | some tail => do
      let (d,rest) ← datum tail
      pure (some d,rest)
  return (.badReceiver x m recv arg,← close (← take [.rp] ts))

def methodTrial (ts : Tokens) : Option (Trial × Tokens) := do
  let ⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::ts := ts | none
  let (f,ts) ← name (← take [.lc,.word "function",.star] ts)
  let (first,ts) ← name (← take [.lp,.rp,.lc,.rc,.word "let"] ts)
  let ts ← take [.eq] ts
  if let some rest := take [.word "new",.word "Test262Error",.lp,.rp,.semi,.word "let"] ts then
    let (it,rest) ← name rest
    guard (f != it && f != first && it != first)
    let rest ← take [.eq,.word f,.lp,.rp,.semi,.word "try",.lc,
      .word "new",.word it,.dot] rest
    let (m,rest) ← method rest
    let (caught,rest) ← name (← take [.lp,.word first,.rp,.semi,.rc,.word "catch",.lp] rest)
    guard (caught != first)
    let rest ← take [.rp,.lc,.word "if",.lp,.word caught,.different,
      .word first,.rp,.lc,.word "throw"] rest
    guard (!rest.head?.any (fun t => t.line))
    return (.method f it m (some (first,caught)),← take [.word caught,.semi,.rc,.rc,.rc] rest)
  guard (f != first)
  let (m,ts) ← method (← take [.word f,.lp,.rp,.semi,.word "new",.word first,.dot] ts)
  return (.method f first m none,← close (← take [.lp,.rp] ts))

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  if let some tail := take [.lp] ts then
    let (v,tail) ← readTerm tail
    return (.truth v,← finish (← label tail))
  if let some tail := take [.dot,.word "sameValue",.lp] ts then
    let (a,tail) ← readTerm tail
    let (b,tail) ← readTerm (← take [.comma] tail)
    return (.same a b,← finish (← label tail))
  let ts ← take [.dot,.word "throws",.lp,.word "TypeError",.comma] ts
  let (t,ts) ← match take [.word "function",.lp,.rp,.lc] ts with
    | some rest => trial rest
    | none => methodTrial ts
  return (.throws t,← finish (← label ts))

def descriptor (ts : Tokens) : Option (Probe × Tokens) := do
  let ts ← take [.comma,.lc] ts
  let (value,ts) ← match take [.word "value",.colon] ts with
    | none => some (none,ts)
    | some tail => do
      let (d,tail) ← datum tail
      pure (some d,← take [.comma] tail)
  let (w,ts) ← boolean (← take [.word "writable",.colon] ts)
  let (e,ts) ← boolean (← take [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← boolean (← take [.comma,.word "configurable",.colon] ts)
  let ts := (take [.comma] ts).getD ts
  return (.descriptor value w e c,← take [.rc] ts)

def checkField (ts : Tokens) : Option (Command × Tokens) := do
  let (helper,ts) ← word ts
  let (v,ts) ← readTerm (← take [.lp] ts)
  let (k,ts) ← property (← take [.comma] ts)
  let (op,ts) ← match helper with
    | "verifyProperty" => descriptor ts
    | "verifyNotEnumerable" => some (.hidden,ts)
    | "verifyNotWritable" => some (.readonly,ts)
    | "verifyConfigurable" => some (.configurable,ts)
    | _ => none
  return (.verify v k op,← finish (← take [.rp] ts))

def statement (ts : Tokens) : Option (Command × Tokens) := do
  if let some tail := take [.word "function"] ts then
    let star := take [.star] tail
    let (x,tail) ← name (star.getD tail)
    let (b,tail) ← body star.isSome tail
    return (.define x star.isSome b,tail)
  if let some tail := take [.word "var"] ts then
    let (x,tail) ← name tail
    if let some rest := finish tail then return (.declare x (.datum .undef),rest)
    let (e,rest) ← readTerm (← take [.eq] tail)
    return (.declare x e,← finish rest)
  if let some tail := take [.word "assert"] ts then return ← assertion tail
  if let some result := checkField ts then return result
  let (x,tail) ← name ts
  if let some rest := take [.dot,.word "prototype",.eq] tail then
    let (d,rest) ← datum rest
    return (.replaceProto x d,← finish rest)
  if let some rest := take [.eq] tail then
    let (e,rest) ← readTerm rest
    return (.assign x e,← finish rest)
  let (.call e args,rest) ← readTerm ts | none
  return (.invoke (.call e args),← finish rest)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← statement ts
    return c :: (← commands n rest)

end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 48 ts⟩
end JsProof.Test262.GeneratorMeta
