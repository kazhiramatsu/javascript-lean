import Test262ClassExtendsSyntax

/-!
Bound constructor successes and failures, throwing and counting
accessors, comma-expression effects, and primitive/method rejections.
Assertions and final cleanup must appear in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (assertionEnd)
open ClassDefault.Read (natural same postfixIncrement)

def boundVar (name : String) := take [.word "var",.word name,.eq,.word "function",.lp,.rp,.lc,.rc,
  .dot,.word "bind",.lp,.rp,.semi]

def bareOrSetter (isSetter : Bool) (t : Tokens) : Option Program := do
  let t ← boundVar "Base" t
  let (poison,t) ← if isSetter then
      (ClassOverride.Read.thrown
        (← take [.word "set",.colon,.word "function",.lp,.rp] (← descriptor "Base" t))).bind
          (fun (msg,rest) => (take [.rc,.rp,.semi] rest).map fun more => (Poison.setter msg,more))
    else some (.absent,t)
  let (expected,[]) ← throws "C" [.word "Base"] t | none
  return .attempts [⟨.boundPlain,poison,expected⟩]

def boundSuccess (t : Tokens) : Option Program := do
  let t ← boundVar "bound" t
  let t ← same (← take [.word "bound",.dot,.word "prototype",.eq,.lc,.rc,.semi,
    .word "class",.word "C",.word "extends",.word "bound",.lc,.rc] t)
  let [] ← assertionEnd (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "new",
    .word "C",.lp,.rp,.rp,.comma,.word "C",.dot,.word "prototype"] t) | none
  return .bound

def countGetter (t : Tokens) : Option (V × Tokens) := do
  let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc] (← descriptor "Base" t)
  let t ← take [.word "return"] (← postfixIncrement "calls" t)
  sameLine t
  let (value,t) ← ProxyOrigin.Read.literal t
  return (value,← take [.semi,.rc,.comma,.word "configurable",.colon,.word "true",.rc,.rp,.semi] t)

def calls (t : Tokens) : Option (Nat × Tokens) := do
  let (value,t) ← natural (← take [.word "calls",.comma] (← same t))
  return (value,← assertionEnd t)

def countStart (t : Tokens) := do
  let (value,t) ← natural (← take [.word "var",.word "calls",.eq] t)
  return (value,← take [.semi] t)

def counts (t : Tokens) : Option Program := do
  let (start,t) ← countStart t
  let (first,t) ← countGetter (← boundVar "Base" t)
  let (want,t) ← calls (← take [.word "class",.word "C",.word "extends",.word "Base",.lc,.rc] t)
  let (reset,t) ← natural (← take [.word "calls",.eq] t)
  let (second,t) ← countGetter (← take [.semi] t)
  let (expected,t) ← throws "C" [.word "Base"] t
  let (after,[]) ← calls t | none
  return .getter ⟨start,first,want,reset,second,expected,after⟩

def sequence (t : Tokens) : Option Program := do
  let (start,t) ← countStart t
  let t ← take [.word "class",.word "C",.lc,.rc,.word "class",.word "D",.word "extends",
    .lp,.word "calls"] t
  sameLine t
  let (want,t) ← calls (← take [.increment,.comma,.word "C",.rp,.lc,.rc] t)
  let (.string label,t) ← stringKey (← take [.word "typeof",.word "D",.comma] (← same t)) | none
  let t ← same (← assertionEnd t)
  let t ← assertionEnd (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "D",.rp,
    .comma,.word "C"] t)
  let [] ← assertionEnd (← take [.word "C",.dot,.word "prototype",.comma,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "D",.dot,.word "prototype",.rp] (← same t)) | none
  return .sequence start want label

def absolute : List Lexeme := [.word "Math",.dot,.word "abs"]
def absProp : List Lexeme := absolute ++ [.dot,.word "prototype"]

def invalid (t : Tokens) : Option Program := do
  let (first,t) ← expected t
  let (primitive,t) ← natural
    (← take [.word "class",.word "C",.word "extends"] (← callback t))
  let t ← assertionEnd (← take [.lc,.rc,.rc] t)
  let (second,t) ← throws "C" absolute t
  let (last,t) ← expected t
  let (proto,t) ← ProxyOrigin.Read.literal (← take (absProp ++ [.eq]) (← callback t))
  let t ← take ([.semi,.word "class",.word "C",.word "extends"] ++ absolute ++ [.lc,.rc,.rc]) t
  let [] ← take ([.word "delete"] ++ absProp ++ [.semi]) (← assertionEnd t) | none
  return .invalid ⟨num primitive,first,second,proto,last⟩

end Read

def parse (t : Tokens) := Read.classExpr false t <|> Read.classExpr true t <|>
  Read.triple .arrow t <|> Read.triple .asyncFn t <|> Read.triple .generator t <|>
  Read.triple .asyncGenerator t <|> Read.bareOrSetter false t <|> Read.bareOrSetter true t <|>
  Read.proxy t <|> Read.boundSuccess t <|> Read.counts t <|> Read.sequence t <|> Read.invalid t
end JsProof.Test262.ClassExtends
