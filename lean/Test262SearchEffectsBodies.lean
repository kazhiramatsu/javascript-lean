import Test262SearchEffectsSyntax

/-! Hook bodies capture the top-level bindings by reference. The reader
separates the ordered effects from the final return or throw. Only the
empty parameter list is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.SearchEffects.Parser

abbrev Reader := SearchScripts.Parser.Reader
abbrev Tokens := SearchScripts.Parser.Tokens

def term : Reader Term
  | .word id :: rest =>
    if localName id then some (.name id,rest)
    else SearchScripts.Parser.term (.word id :: rest)
  | xs => SearchScripts.Parser.term xs

def storage (base : Term) : Bool := SearchScripts.Parser.storage base

def errorKind : String → Option Fault
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "Test262Error" => some .testError
  | "Error" => some .error
  | _ => none

def hookName : String → Option HookName
  | "valueOf" => some .valueOf
  | "toString" => some .stringify
  | _ => none

private def raised : Reader Fault
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .rp :: .semi :: rest
  | .word "throw" :: .word "new" :: .word ctor :: .lp :: .text _ :: .rp :: .semi :: rest =>
    do return (← errorKind ctor,rest)
  | _ => none

private def operation : Reader Action
  | .word "if" :: .lp :: .word id :: .rp :: .lc :: xs => do
    guard (localName id)
    let (e,.rc :: tail) ← raised xs | none
    return (.rejectIf id e,tail)
  | .word "delete" :: xs => do
    let (base,tail) ← term xs
    guard (storage base)
    let (key,.semi :: rest) ← SearchScripts.Parser.property tail | none
    return (.remove base key,rest)
  | .word id :: .question :: .semi :: tail => do
    guard (localName id)
    return (.increment id,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← term xs | none
    return (.assign id v,tail)
  | xs => do
    let (base,tail) ← term xs
    guard (storage base)
    let (key,.gt :: more) ← SearchScripts.Parser.property tail | none
    let (v,.semi :: rest) ← term more | none
    return (.write base key v,rest)

private def returned : Reader Term
  | .word "return" :: xs => do
    let (v,tail) ← term xs
    match tail with
    | .semi :: .rc :: rest | .rc :: rest => return (v,rest)
    | _ => none
  | _ => none

private def finish : Reader End
  | .rc :: rest => some (.normal (.scalar (.constant .undef)),rest)
  | .word "return" :: .word "this" :: .semi :: .rc :: rest
  | .word "return" :: .word "this" :: .rc :: rest => some (.receiver,rest)
  | .word "return" :: xs => do
    let (v,tail) ← returned (.word "return" :: xs)
    return (.normal v,tail)
  | .word "if" :: .lp :: .word id :: .rp :: .lc :: xs => do
    guard (localName id)
    let (yes,.word "else" :: .lc :: tail) ← returned xs | none
    let (no,.rc :: rest) ← returned tail | none
    return (.choose id yes no,rest)
  | xs => do
    let (e,.rc :: tail) ← raised xs | none
    return (.fail e,tail)

private def body (rev : List Action) : Nat → Reader Program
  | 0, _ => none
  | fuel+1, xs => do
    match finish xs with
    | some (result,tail) => return (⟨rev.reverse,result⟩,tail)
    | none =>
      let (a,tail) ← operation xs
      body (a :: rev) fuel tail

def program (xs : Tokens) := body [] xs.length xs

def function : Reader Program
  | .word "function" :: .lp :: .rp :: .lc :: xs => program xs
  | _ => none

private def hook : Reader (HookName × Program)
  | .word name :: .colon :: xs => do
    let tag ← hookName name
    let (code,tail) ← function xs
    return ((tag,code),tail)
  | _ => none

private def close : Tokens → Option Tokens
  | .rc :: xs | .comma :: .rc :: xs => some xs
  | _ => none

def methods : Reader Methods
  | .lc :: xs => do
    let (first,tail) ← hook xs
    if let some after := close tail then return ([first],after)
    let .comma :: rest := tail | none
    let (second,more) ← hook rest
    guard (first.1 ≠ second.1)
    return ([first,second],← close more)
  | _ => none

end JsProof.Test262.SearchEffects.Parser
