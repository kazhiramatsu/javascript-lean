import Test262RegExpKindRun

/-! Every query names the same reference. In the unbound form,
the reference must instead be a recognized intrinsic global. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpKind.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def family : String → Option Family
  | "TypeError" => some .typeError
  | "RegExp" => some .regexp
  | "Object" => some .object
  | "Function" => some .function
  | _ => none

def expected : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

def item : Reader (String × Query)
  | .word "typeof" :: .word name :: .comma :: .text s :: xs => some ((name,.typeName s),xs)
  | .word name :: .dot :: .word "constructor" :: .comma :: .word ref :: xs =>
    do return ((name,.constructorIs (← family ref)),xs)
  | .word name :: .word "instanceof" :: .word ref :: .comma :: xs => do
    let (b,tail) ← expected xs
    return ((name,.instanceOf (← family ref) b),tail)
  | .word ref :: .dot :: .word "prototype" :: .dot :: .word "isPrototypeOf" ::
      .lp :: .word name :: .rp :: .comma :: xs => do
    let (b,tail) ← expected xs
    return ((name,.isPrototypeOf (← family ref) b),tail)
  | _ => none

def assertion : Reader (String × Query)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,tail) ← item ts
    return (q,← close none tail)
  | _ => none

def queries (name : String) (caught : Bool) : Nat → Tokens → Option (List Query)
  | _,[] => if caught then none else some []
  | _,[.rc] => if caught then some [] else none
  | k+1,xs => do
    let ((ref,q),tail) ← assertion xs
    guard (name = ref)
    return q :: (← queries name caught k tail)
  | 0,_ => none

def named (name : String) (target : Target) (caught : Bool) (xs : Tokens) :
    Option Program := do
  guard (RegExpIdentity.Parser.localName [] name)
  let qs ← queries name caught xs.length xs
  guard (!qs.isEmpty)
  return ⟨target,qs⟩

end JsProof.Test262.RegExpKind.Parser
