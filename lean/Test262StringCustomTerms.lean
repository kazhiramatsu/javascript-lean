import Test262StringCustomRun

/-! The sole local function declaration may appear after the return.
The returned name must exactly match that declaration. There is no
alternative resolution through an outer variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringCustom.Parser
open TypedArrayBrands (Reader Tokens)
open StringHint.Parser (legal methodKey)
open BigIntMethod.Parser (blockEnd)

def code : Reader Code
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .word name :: .semi ::
      .word "function" :: .word declared :: .lp :: .rp :: .lc :: .rc :: .rc :: tail => do
    guard (legal name ∧ declared = name)
    return (.localFunction,tail)
  | ts => do
    let (c,tail) ← StringHint.Parser.method ts
    return (.closed c,tail)

def members (used : List String) : Nat → Reader (List Member)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: rest := ts then return ([],rest)
    let .word name :: .colon :: tail := ts | none
    guard (!used.contains name)
    let k ← methodKey name
    let (body,tail) ← code tail
    match tail with
    | .rc :: rest => return ([⟨k,body⟩],rest)
    | .comma :: rest =>
      let (fields,rest) ← members (name :: used) n rest
      return (⟨k,body⟩ :: fields,rest)
    | _ => none

def assignment : Reader Member
  | .word name :: .gt :: ts => do
    let k ← methodKey name
    let (body,.semi :: tail) ← code ts | none
    return (⟨k,body⟩,tail)
  | _ => none

def assignments (subject : String) : Nat → Reader (List Member)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let .word base :: .dot :: tail := ts | return ([],ts)
    guard (base = subject)
    let (field,rest) ← assignment tail
    let (ps,rest) ← assignments subject n rest
    return (field :: ps,rest)

def generated (name : String) : Reader (String × Base)
  | .word owner :: .dot :: .word "prototype" :: .dot :: xs => do
    guard (owner = name)
    let (field,.word "var" :: .word obj :: .gt :: .word "new" :: .word ctor :: tail) ←
      assignment xs | none
    guard (name = ctor ∧ legal obj ∧ obj ≠ name)
    match tail with
    | .semi :: rest | .lp :: .rp :: .semi :: rest =>
      return ((obj,.instanceValue field),rest)
    | _ => none
  | ts => some ((name,.function),ts)

def target : Reader (List String × String × Base)
  | .word "function" :: .word name :: .lp :: .rp :: .lc :: .rc :: .semi :: xs => do
    guard (legal name)
    let ((obj,base),tail) ← generated name xs
    return (([name,obj],obj,base),tail)
  | .word "var" :: .word obj :: .gt :: .lc :: xs => do
    guard (legal obj)
    let (fields,.semi :: tail) ← members [] (xs.length+1) xs | none
    return (([obj],obj,.literal fields),tail)
  | _ => none

def creation (used : List String) (obj : String) : Reader String
  | .word "var" :: .word result :: .gt :: .word "new" :: .word "String" ::
      .lp :: .word arg :: .rp :: .semi :: tail => do
    guard (arg = obj ∧ legal result ∧ !used.contains result)
    return (result,tail)
  | _ => none

end JsProof.Test262.StringCustom.Parser
