import Test262RegExpSweepScript
import Test262GlobalNames

/-! Link literal spelling and flags to the same pattern used for
both the fast count check and the derivation of all exec calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSweep.Parser
open TypedArrayBrands (Reader Tokens)

def close : Tokens → Option Tokens
  | .rp :: .semi :: xs => some xs
  | .comma :: .text _ :: .rp :: .semi :: xs => some xs
  | _ => none

def subject : Reader (String × Input)
  | .word "var" :: .word name :: .gt :: .text left :: xs => do
    guard (Realm.scriptIdentifier name)
    match xs with
    | .semi :: rest => return ((name,.direct left),rest)
    | .sign false :: .text right :: .semi :: rest => return ((name,.add left right),rest)
    | _ => none
  | _ => none

def trial (g : Bool) (input : Input) (name : String) : Option Trial := do
  let raw ← RegExpModifier.spelling name
  let parsed ← RegExpModifier.compile raw
  let .basic (.one c) := parsed.rule.body | none
  guard (parsed = literal c g)
  return ⟨⟨raw,false⟩,c,input⟩

def negative (ts : Tokens) : Option ((String × Trial) × Tokens) := do
  let ((name,input),.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word pattern ::
      .dot :: .word "exec" :: .lp :: .word ref :: .rp :: .comma :: .word "null" :: xs) ←
    subject ts | none
  guard (name = ref)
  return ((name,← trial false input pattern),← close xs)

def declarations : Reader (String × String × String)
  | .word "var" :: .word rx :: .gt :: .word pattern :: .semi ::
      .word "var" :: .word k :: .gt :: .decimal 0 :: .semi :: rest => do
    guard (Realm.scriptIdentifier rx && Realm.scriptIdentifier k)
    return ((rx,pattern,k),rest)
  | _ => none

def body (x : Names) : Tokens → Option Tokens
  | .word "while" :: .lp :: .word rx :: .dot :: .word "exec" ::
      .lp :: .word s :: .rp :: .word "!==" :: .word "null" :: .rp :: .lc ::
      .word k :: .question :: .semi :: .rc :: rest => do
    guard (rx = x.regexp ∧ s = x.source ∧ k = x.counter)
    return rest
  | _ => none

def assertion (x : Names) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word s ::
      .dot :: .word "length" :: .comma :: .word k :: rest => do
    guard (x.source = s ∧ x.counter = k)
    close rest
  | _ => none

def counting (ts : Tokens) : Option ((Names × Trial) × Tokens) := do
  let ((name,input),more) ← subject ts
  let ((rx,pattern,k),tail) ← declarations more
  let x : Names := ⟨name,rx,k⟩
  let after ← body x tail
  return ((x,← trial true input pattern),← assertion x after)

end JsProof.Test262.RegExpSweep.Parser
