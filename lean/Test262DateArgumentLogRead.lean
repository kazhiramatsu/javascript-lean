import Test262DateArgumentLogRun
import Test262DateCoercionRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateArgumentLog
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (natural same)

abbrev lexAll := DateCoercion.lexAll

def updates (n x a : String) (t : Tokens) : Option (Bool × Tokens) := do
  let increment : List Runtime.Lexeme := [.word n,.addEq,.number 1,.semi]
  let record : List Runtime.Lexeme := [.word x,.eq,.word "this",.semi,.word a,.eq,.word "arguments",.semi]
  if let some t := take increment t then
    return (true,← take record t)
  return (false,← take increment (← take record t))

def parse (ts : Tokens) : Option Program := do
  let (obj,t) ← DateCoercion.target ts
  let (n,t) ← DateCoercion.binding (obj::DateCoercion.reserved) t
  let (x,t) ← DateCoercion.binding (obj::n::DateCoercion.reserved)
    (← take [.eq,.number 0,.semi] t)
  let (a,t) ← localName (← take [.comma] t)
  guard (!(obj::x::n::DateCoercion.reserved).contains a)
  let (first,t) ← updates n x a (← DateCoercion.method obj (← take [.semi] t))
  let t ← DateCoercion.call obj (← take [.rc,.semi] t)
  let (count,t) ← natural (← take [.word n,.comma] (← same (← take [.semi] t)))
  let t ← endAssert (← take [.word x,.comma,.word obj] (← same (← endAssert t)))
  let (len,t) ← natural (← take [.word a,.dot,.word "length",.comma] (← same t))
  let (s,t) ← text (← take [.word a,.lb,.number 0,.rb,.comma] (← same (← endAssert t)))
  let [] ← endAssert t | none
  return ⟨first,count,len,s⟩

end JsProof.Test262.DateArgumentLog
