import Test262StringNullHookLookup

/-! This closed setup is reusable by the other methods with a null
symbol hook. Its two ordinary function bodies have no free variables
apart from the intrinsic harness error constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringNullHook

theorem each {f : α → Bool} {xs : List α} (ok : xs.all f = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro _ no; cases no
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro x member
    cases member with
    | head => exact ok.1
    | tail _ rest => exact ih ok.2 x rest

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open Objects.Strings.Protocol (Hook)
open BigIntMethod.Parser (blockEnd)

def constant : Reader Text
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .text s :: tail => do
    let .semi :: rest ← blockEnd tail | none
    return (s,rest)
  | _ => none

def thrower : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: .word "throw" :: .word "new" ::
      .word "Test262Error" :: .lp :: xs => do
    let .rp :: tail := (match xs with | .text _ :: ys => ys | ys => ys) | none
    let .semi :: rest ← blockEnd tail | none
    return rest
  | _ => none

def head (hk : Hook) : Reader (String × Text) := fun ts => do
  let (name,.word first :: .lb :: .word "Symbol" :: .dot :: .word key :: .rb ::
    .gt :: .word "null" :: .semi :: .word second :: .dot :: .word "toString" ::
    .gt :: rest) ← StringHook.Parser.empty ts | none
  let (q,.word third :: .dot :: .word "valueOf" :: .gt :: tail) ← constant rest | none
  guard (first = name ∧ second = name ∧ third = name ∧
    Symbols.lookup key = some (StringEdition.identifierOf hk))
  return ((name,q),← thrower tail)

end Parser
end JsProof.Test262.StringNullHook
