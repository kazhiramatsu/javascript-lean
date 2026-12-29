import Test262IteratorProposalExponentProofs
import Test262IteratorPowerRead

/-! Powers are restricted to the two host observations. The base
must be an unsigned literal. The only binary subtraction subtracts
one after exponentiation. The ordinary lexer rejects split stars. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalExponent
open BoundInvocation (Input Reader)
open IteratorProposalNoCoerce (generator)
open IteratorProposalValidation (fault)
open PrototypeGuards (consume lines)
open JsProof.Test262.Runtime (Tokens)
open Objects.Iteration.Proposal (Fault)

abbrev lexAll := IteratorPower.lexAll

def size : Reader Size
  | .number 2 :: .word "**" :: .number 32 :: .minus :: .number 1 :: t => some (.predecessor,t)
  | .number 2 :: .word "**" :: .number 32 :: t => some (.low,t)
  | .number 2 :: .word "**" :: .number 53 :: t => some (.high,t)
  | .minus :: .number n :: t => some (.literal true n,t)
  | .number n :: t => some (.literal false n,t)
  | _ => none

def wrapped : Reader (Option Fault)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: t => do
    return (some (← fault error),← consume [.comma,.lp,.rp,.arrow,.lc] t)
  | t => some (none,t)

def call (it : String) (m : Mode) : Reader Trial := fun ts => do
  let (e,t) ← wrapped ts
  let (arg,t) ← size (← consume [.word it,.dot,.word m.method.name,.lp] t)
  let t ← PrototypeGlobals.finish t
  let t ← if e.isSome then do PrototypeGlobals.finish (← consume [.rc] t) else some t
  return (⟨arg,e⟩,t)

def trials (it : String) (m : Mode) : Nat → Input → Option (List Trial)
  | _,[] => some []
  | n+1,t => do
    let (q,t) ← call it m t
    return q::(← trials it m n t)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  let (it,t) ← generator (ts.map Runtime.Token.lexeme)
  let (_,t0) ← wrapped t
  let .word name :: _ ← consume [.word it,.dot] t0 | none
  let m ← match name with
    | "chunks" => some Mode.chunks
    | "windows" => some Mode.windows
    | _ => none
  let q::qs ← trials it m 12 t | none
  return ⟨m,q::qs⟩

end JsProof.Test262.IteratorProposalExponent
