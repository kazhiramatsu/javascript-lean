import Test262AccessorNames

/-! A descriptor can install a getter that executes a sequence of numeric
writes, deletions and captured-variable updates. The shared search model
already gives the ordered heap effects, exceptions and array length rule.
No getter can invoke an arbitrary callback or mutate intrinsic methods. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.AccessorScripts.Parser
open Objects SearchEffects

private def edit : Reader Action
  | .word "delete" :: xs => do
    let (base,more) ← term xs
    guard (SearchEffects.Parser.storage base)
    let (k,.semi :: tail) ← property more | none
    return (.remove base k,tail)
  | .word id :: .question :: .semi :: tail
  | .word id :: .word "+=" :: .decimal 1 :: .semi :: tail => do
    guard (AccessorScripts.localName id)
    return (.increment id,tail)
  | .word id :: .gt :: xs => do
    guard (AccessorScripts.localName id)
    let (v,.semi :: tail) ← term xs | none
    return (.assign id v,tail)
  | xs => do
    let (base,more) ← term xs
    guard (SearchEffects.Parser.storage base)
    let (k,.gt :: rest) ← property more | none
    let (v,.semi :: tail) ← term rest | none
    return (.write base k v,tail)

private def ending : Reader End
  | .word "return" :: .word "this" :: .semi :: .rc :: tail
  | .word "return" :: .word "this" :: .rc :: tail => some (.receiver,tail)
  | .word "return" :: xs => do
    let (v,more) ← term xs
    match more with
    | .rc :: tail | .semi :: .rc :: tail => return (.normal v,tail)
    | _ => none
  | .word "throw" :: .word "new" :: .word name :: .lp :: .rp :: .semi :: .rc :: tail
  | .word "throw" :: .word "new" :: .word name :: .lp :: .text _ :: .rp :: .semi :: .rc :: tail =>
    do return (.fail (← SearchEffects.Parser.errorKind name),tail)
  | .rc :: tail => some (.normal (.scalar (.constant .undef)),tail)
  | _ => none

private def content (rev : List Action) : Nat → Reader SearchEffects.Program
  | 0, _ => none
  | fuel+1, xs => do
    if let some (result,tail) := ending xs then return (⟨rev.reverse,result⟩,tail)
    let (cmd,tail) ← edit xs
    content (cmd :: rev) fuel tail

private def member : Reader Member
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (p,tail) ← content [] xs.length xs
    return (.getter (.simple p),tail)
  | .word "set" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: .rc :: tail =>
    some (.setter,tail)
  | .word "value" :: .colon :: xs => do
    let (v,tail) ← term xs
    return (.data v,tail)
  | _ => none

private def close : Reader (Option Bool)
  | .rc :: .rp :: .semi :: xs | .comma :: .rc :: .rp :: .semi :: xs =>
    some (none,xs)
  | .comma :: .word "configurable" :: .colon :: .word flag :: .rc :: .rp :: .semi :: xs
  | .comma :: .word "configurable" :: .colon :: .word flag :: .comma :: .rc ::
      .rp :: .semi :: xs => do
    guard (flag == "true" || flag == "false")
    return (some (flag == "true"),xs)
  | _ => none

private def key : Reader Key
  | .text units :: xs => do
    guard (SearchScripts.protectedKey units)
    return (.string units,xs)
  | .decimal n :: xs => do
    guard (n ≤ 2^53)
    return (Assign.indexKey n,xs)
  | _ => none

def definition : Reader Definition
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (base,.comma :: rest) ← term xs | none
    guard (SearchEffects.Parser.storage base)
    let (k,.comma :: .lc :: more) ← key rest | none
    let (desc,after) ← member more
    let (config,tail) ← close after
    return (⟨base,k,desc,config⟩,tail)
  | _ => none

end JsProof.Test262.AccessorScripts.Parser
