import Test262AnnexDateObjectRun

/-! Require the complete ordinary empty object literal. The local
declarations cannot shadow the Date constructor or assertion helpers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.AnnexDateObject
open Objects Objects.Dates
open AnnexDate (table Ready)
open AnnexDateYear (W Operation perform Performed)
open GeneratorMeta (V key str num ascii)
open Objects.Assign (bind_some_iff)
open ProtoRealm.Read (take)
open EnumerateOwnFlag (endAssert)
open JsProof.Test262.Runtime (Tokens)
open AnnexDateYear (assertion compareNumber constructorArgs argument stored)

abbrev lexAll := AnnexDateYear.lexAll

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "date",.eq,.word "new",.word "Date",.lp,.lc,.rc,.rp,.semi] ts
  if let some (same,u) := assertion t then
    let v ← take [.word "date",.dot,.word "getYear",.lp,.rp] u
    let (k,[]) ← compareNumber same v | none
    return .get k
  let (xs,u) ← constructorArgs (← take [.word "var",.word "expected",.eq] t)
  let u ← take [.dot,.word "valueOf",.lp,.rp,.semi] u
  let (same,u) ← assertion u
  let (arg,u) ← argument u
  let u ← endAssert (← take [.comma,.word "expected"] u)
  let (storedSame,u) ← assertion u
  let [] ← endAssert (← take [.comma,.word "expected"] (← stored u)) | none
  return .saved xs arg same storedSame

end JsProof.Test262.AnnexDateObject
