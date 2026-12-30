import Test262StringReplaceMatrixSyntax

/-! Read the actual method, origin, parameter order and expectations.
The local literal and the foreign constructor have distinct syntax.
Initial TypeError checks demand a matching assertion and callback. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

def metadata (cs : Chars) : Option Item := do
  if let some rest := eat "typeof String.prototype.replaceAll, " cs then
    return .action (.typeCheck (← value ");" rest))
  if let some rest := eat "String.prototype.replaceAll.name, " cs then
    return .action (.nameCheck (← value ");" rest))
  let c :: tail ← eat "String.prototype.replaceAll.length, " cs | none
  guard (c.isDigit && exactLine ");" tail)
  return .action (.lengthCheck (c.toNat-48))

def failure (cs : Chars) : Option Item := do
  if let some rest := eat "String.prototype.replaceAll.call(" cs then
    if exactLine "undefined));" rest then return .action (.raises .absentReceiver)
    guard (exactLine "null));" rest)
    return .action (.raises .nullReceiver)
  let rest ← eat "\"\".replaceAll(" cs
  if let some args := eat "g.RegExp(" rest then
    return .action (.raises (.regexp .foreignRealm (← value "), \"\"));" args)))
  let (q,tail) ← literal rest
  guard (exactLine ", \"\"));" tail)
  return .action (.raises (.regexp .localRealm q))

def regexp : Reader (Home × Text) := fun cs => do
  if let some args := eat "g.RegExp(" cs then
    let (q,tail) ← quoted args
    return ((.foreignRealm,q),← eat ", \"g\"), " tail)
  let (q,rest) ← literal cs
  return ((.localRealm,q),← eat "g, " rest)

def replace (s : Text) (args : Chars) : Option Item := do
  if exactLine "{" args then return .hook s
  let ((realm,q),xs) ← regexp args
  let (t,rest) ← quoted xs
  let expected ← value ");" (← eat "), " rest)
  return .action (.regular realm s q t expected)

def own : Reader Own := fun cs => do
  if let some rest := eat "toString()" cs then return (.stringMethod,rest)
  return (.valueMethod,← eat "valueOf()" cs)

def invocation (cs : Chars) : Option Item := do
  let (s,xs) ← quoted cs
  if let some args := eat ".replace(" xs then return ← replace s args
  let (q,tail) ← quoted (← eat ".replaceAll(" xs)
  let (mode,after) ← own (← eat ", () => ({" tail)
  let v ← value ");" (← eat "{ return 1; }})), " after)
  return .action (.arrow mode s q v)

def assertion (cs : Chars) : Option Item := do
  let xs ← eat "assert." cs
  if let some rest := eat "throws(TypeError, () => " xs then return ← failure rest
  let rest ← eat "sameValue(" xs
  match rest with
  | '"'::_ => invocation rest
  | _ => metadata rest

def mimic (cs : Chars) : Option Item := do
  let fs ← eat "\"\".replaceAll({[Symbol.match]: neverCalled, flags: " cs
  if exactLine "undefined}, \"\");" fs then return .mimic .missing
  if exactLine "null}, \"\");" fs then return .mimic .nullValue
  return .mimic (.string (← value "}, \"\");" fs))

def hook (cs : Chars) : Option Item := do
  if let some rest := eat "[Symbol.replace]: () => " cs then
    return .returns (← value "," rest)
  if let some rest := eat "flags: " cs then return .flags (← value "," rest)
  let (t,xs) ← quoted (← eat "}, " cs)
  return .endHook t (← value ");" (← eat "), " xs))

end JsProof.Test262.StringReplaceMatrix
