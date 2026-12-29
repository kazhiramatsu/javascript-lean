import Test262EntrySequenceHooks

/-! Read a finite chain of zero-based strict equality tests. The only
operation on the counter is a prefix increment in the selected branch.
The final else returns a fresh object with done set to true. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open DescriptorScripts.Parser (Tokens Reader)
open EntryArray (closeObject)
open Assignments (ascii)

def abortBody : Tokens → Option Tokens
  | .lp :: .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
    .lp :: .text _ :: .rp :: .semi :: .rc :: rest => some rest
  | _ => none

def change : Reader Bool
  | .word "Array" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" ::
    .dot :: .word "iterator" :: .rb :: .gt :: .word "function" :: ts => do
    let .semi :: after ← abortBody ts | none
    return (true,after)
  | ts => some (false,ts)

def raw : Reader Form
  | .lb :: .text k :: .comma :: .text v :: .rb :: more => some (.array k v,more)
  | .lc :: .text a :: .colon :: .text k :: .comma :: .text b :: .colon ::
    .text v :: .comma :: .word "get" :: .lb :: .word "Symbol" :: .dot ::
    .word "iterator" :: .rb :: body => do
    guard (decide (a = ascii "0") && decide (b = ascii "1"))
    return (.fields k v,← closeObject (← abortBody body))
  | _ => none

-- The factory has only the label parameter. Every ignored argument
-- must be a literal string and the function never touches arguments.
def argumentsEnd : Tokens → Option Tokens
  | .rp :: more => some more
  | .comma :: .text _ :: more => argumentsEnd more
  | _ => none

def produce : Option Hooks → Reader Form
  | none,ts => raw ts
  | some hooks,.word call :: .lp :: .text label :: ts => do
    guard (call == hooks.builder)
    return (.labeled label,← argumentsEnd ts)
  | _,_ => none

def arm (hooks : Option Hooks) (counter : String) (ordinal : Nat) : Reader Branch
  | .word "if" :: .lp :: .word test :: .gt :: .gt :: .gt :: .decimal n ::
    .rp :: .lc :: .question :: .word increment :: .semi :: body => do
    guard (test == counter && increment == counter && ordinal == n && n < 9007199254740991)
    let (write,.word "return" :: .lc :: .word "done" :: .colon :: .word "false" ::
      .comma :: .word "value" :: .colon :: item) ← change body | none
    guard (!write || hooks.isNone)
    let (entry,tail) ← produce hooks item
    let .semi :: .rc :: .word "else" :: more ← closeObject tail | none
    return (⟨write,entry⟩,more)
  | _ => none

def alternatives (hooks : Option Hooks) (counter : String) :
    Nat → Nat → Reader (List Branch)
  | 0,_,_ => none
  | _+1,_,.lc :: .word "return" :: .lc :: .word "done" :: .colon ::
    .word "true" :: rest => do
    let .semi :: .rc :: tail ← closeObject rest | none
    return ([],tail)
  | fuel+1,n,ts => do
    let (branch,more) ← arm hooks counter n ts
    let (others,tail) ← alternatives hooks counter fuel (n+1) more
    return (branch :: others,tail)

def factoryBody (hooks : Option Hooks) (ts : Tokens) :
    Option (String × Option Recording × List Branch × Tokens) := do
  let (info,.word "var" :: .word counter :: .gt :: .decimal 0 :: .semi ::
    .word "return" :: .lc :: .word "next" :: .colon :: .word "function" ::
    .lp :: .rp :: .lc :: step) ← opening hooks ts | none
  let (style,body) ← tick counter info step
  let (choices,.rc :: tail) ← alternatives hooks counter (body.length+1) 0 body | none
  guard (!choices.isEmpty)
  let .semi :: .rc :: more ← closeObject tail | none
  let .semi :: rest ← closeObject more | none
  return (counter,style,choices,rest)

end JsProof.Test262.EntrySequence
