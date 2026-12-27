import Test262TypedArrayUpdateRun

/-! Closed lexical environment for the helper, its one fresh sample
and optional Test262Error poison, Symbol, descriptor and setter
bindings. Attribute words are never looked up as variables. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayUpdate

abbrev lexAll := TypedArrayResizeScan.lexAll

namespace Parser
open Objects
open TypedArrayBrands (Tokens Reader)
open TypedArrayDetach.Parser (declaration distinct safe)
open TypedArrayIndex.Parser (key literal)

structure Outside where
  poison : Option String := none
  symbol : Option String := none
  prototype : List String := []
  setters : List Key := []

structure Scope where
  sample : String
  blocked : List String
  poison : Option String
  symbol : Option String
  captured : Option String := none

def Scope.names (s : Scope) := s.blocked ++ (s.sample ::
  (s.poison.toList ++ s.symbol.toList ++ s.captured.toList))

-- In this grammar only an initializer ending in ')' can be followed
-- on a fresh line by a test helper or an assertion identifier.
def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | token :: rest =>
    let next := match token.kind with | .rp => true | _ => false
    let starts := match token.kind with
      | .word "assert" | .word "testWithBigIntTypedArrayConstructors" |
        .word "testWithTypedArrayConstructors" => true
      | _ => false
    let tail := token.kind :: kinds next rest
    if closed && token.line && starts then .semi :: tail else tail

def throwing : Tokens → Option Tokens
  | .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .rp :: .semi :: .rc :: .rc :: .semi :: xs => some xs
  | _ => none

def poison : Tokens → Option Tokens
  | .lc :: .word "valueOf" :: .colon :: .word "function" :: xs => throwing xs
  | .lc :: .word "valueOf" :: xs => throwing xs
  | _ => none

def setter : Tokens → Option Tokens
  | .lc :: .word "set" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: .rp ::
      .semi :: .rc :: .rc :: .semi :: rest => some rest
  | _ => none

def install (proto desc : String) : Nat → Reader (List Key)
  | 0,_ => none
  | n+1,.word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word base :: .comma :: xs => do
    let (k,.comma :: .word value :: .rp :: .semi :: xs) ← key xs | none
    guard (proto == base && value == desc)
    let (ks,tail) ← install proto desc n xs
    return (k :: ks,tail)
  | _+1,xs => some ([],xs)

def before (ts : Tokens) : Option (Outside × Tokens) := do
  let some (name,xs) := declaration ts | return ({},ts)
  match xs with
  | .word "TypedArray" :: .dot :: .word "prototype" :: .semi :: xs =>
    let (desc,xs) ← declaration xs
    let rest ← setter xs
    let (keys,tail) ← install name desc (rest.length+1) rest
    guard (!keys.isEmpty)
    return ({prototype := [name,desc],setters := keys},tail)
  | .word "Symbol" :: .lp :: .rp :: .semi :: rest => return ({symbol := some name},rest)
  | _ => return ({poison := some name},← poison xs)

def value (s : Scope) : Reader Objects.Value
  | .word "null" :: xs => some (.primitive .null,xs)
  | .word "NaN" :: xs => some (.primitive (.number .nan),xs)
  | .word "Infinity" :: xs => some (.primitive (.number .posInfinity),xs)
  | .sign true :: .word "Infinity" :: xs => some (.primitive (.number .negInfinity),xs)
  | .sign false :: .decimal 0 :: xs => some (.primitive (.number .posZero),xs)
  | .sign true :: .decimal 0 :: xs => some (.primitive (.number .negZero),xs)
  | .word name :: xs => do
    if s.poison == some name then return (.object 0,xs)
    if s.symbol == some name then return (.symbol 0,xs)
    let (d,rest) ← literal (.word name :: xs)
    return (.primitive d,rest)
  | xs => do
    let (d,rest) ← literal xs
    return (.primitive d,rest)

end Parser
open TypedArrayDetach.Parser (distinct safe)

theorem Parser.no_shadow {s : Parser.Scope} (valid : distinct s.names = true) :
    ∀ name ∈ s.names, safe name = true := by
  generalize s.names = names at *
  induction names with
  | nil => intro _ impossible;cases impossible
  | cons x xs ih =>
    rw [distinct,Bool.and_eq_true,Bool.and_eq_true] at valid
    intro name member
    cases member with
    | head => exact valid.1.1
    | tail _ later => exact ih valid.2 name later

end JsProof.Test262.TypedArrayUpdate
