import Test262StringCaseCatch
import Test262StringCastInput

/-! Closed guards for named String projections and the in-range
counter loop. The body of every skipped error branch is parsed as
a literal message or a sum of safe reads. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringCaseChecks.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

def fresh (names : List String) (name : String) :=
  Realm.scriptIdentifier name && !names.contains name

def piece (names : List String) : Tokens → Option Tokens
  | .text _ :: tail => some tail
  | .word who :: .dot :: .word prop :: tail => do
    guard (names.contains who && ["length","index","input"].contains prop)
    return tail
  | .word who :: .lb :: .word i :: .rb :: tail => do
    guard (names.contains who && names.contains i)
    return tail
  | .word who :: tail => do
    guard (names.contains who)
    return tail
  | _ => none

def more (names : List String) : Nat → Tokens → Option Tokens
  | _,.rp :: tail => blockEnd tail
  | n+1,.sign false :: xs => do more names n (← piece names xs)
  | _,_ => none

def diagnostic (names : List String) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: xs =>
    more names xs.length xs
  | _ => none

def endGuard : Tokens → Tokens
  | .semi :: tail => tail
  | xs => xs

def projection (lhs rhs key : String) : Tokens → Option Tokens
  | .word "if" :: .lp :: .word a :: .dot :: .word k :: .equal true true ::
    .word b :: .dot :: .word j :: .rp :: .lc :: xs => do
    guard (a = lhs ∧ b = rhs ∧ k = key ∧ j = key)
    return endGuard (← diagnostic [lhs,rhs] xs)
  | _ => none

def loopBody (lhs rhs i : String) : Tokens → Option Unit
  | .word "if" :: .lp :: .word a :: .lb :: .word j :: .rb :: .equal true true ::
    .word b :: .lb :: .word k :: .rb :: .rp :: .lc :: xs => do
    guard (a = lhs ∧ b = rhs ∧ j = i ∧ k = i)
    let [.rc] ← diagnostic [lhs,rhs,i] xs | none
    return ()
  | _ => none

def loopHead (src lhs rhs : String) : Tokens → Option Unit
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
    .word j :: .logical .coalesce :: .word bound :: .dot :: .word "length" :: .semi ::
    .word k :: .question :: .rp :: .lc :: xs => do
    guard (fresh [src,lhs,rhs] i)
    guard (i = j ∧ i = k ∧ bound = rhs)
    loopBody lhs rhs i xs
  | _ => none

end JsProof.Test262.StringCaseChecks.Parser
