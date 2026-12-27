import Test262StringMatcherRun
import Test262StringHookObserve

/-! The lookup and call can each throw. Recording methods capture
only this, the empty-parameter arguments object and a call count.
The prototype path and complete subsequent observations are required. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14500

namespace JsProof.Test262.StringMatcher
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open StringHook.Parser (empty names thrower assignment)

def raised : Reader (Symbols.Constant × Bool)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
      .word "RegExp" :: .dot :: .word "prototype" :: .comma :: .word "Symbol" ::
      .dot :: .word prop :: .comma :: .lc :: .word "get" :: xs => do
    let .lp :: .rp :: .lc :: rest := (match xs with
      | .colon :: .word "function" :: ys => ys
      | ys => ys) | none
    let tail ← StringFlags.Parser.closeDescriptor (← thrower rest)
    return ((← Symbols.lookup prop,true),tail)
  | .word "RegExp" :: .dot :: rest => do
    let (hook,body) ← assignment "prototype" rest
    let .semi :: tail ← thrower body | none
    return ((hook,false),tail)
  | _ => none

def abrupt (ts : Tokens) : Option Program := do
  let ((hook,accessor),tail) ← raised ts
  let key := Key.symbol hook.id
  let patch : StringFlags.Change :=
    if accessor then .define key (.getter .error) else .assignThrow key
  let (b,[]) ← StringFlags.Parser.assertion none (.inherited patch) tail | none
  guard (StringEdition.identifierOf b.method.hook = hook)
  return .abrupt b

def saved (ts : Tokens) : Option Program := do
  let (unused,rest) ← empty ts
  let (n,.word "RegExp" :: .dot :: xs) ← names unused rest | none
  let (hook,.word "var" :: .word rx :: .gt :: start) ←
    StringHook.Parser.capture {n with pattern := "prototype"} xs | none
  guard (StringEdition.Parser.available rx n.all)
  let (literal,.semi :: more) ← StringFlags.Parser.token start | none
  if let .word "var" :: .word name :: _ := more then guard (name ≠ unused)
  let ⟨method,subject,extra,.record obs⟩ ← StringHook.Parser.recorded {n with pattern := rx} hook more | none
  guard method.global
  return .recording ⟨literal,method,subject,extra,obs⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  let xs := StringScripts.Parser.kinds false ts
  Parser.abrupt xs <|> Parser.saved xs

end JsProof.Test262.StringMatcher
