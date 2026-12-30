import Test262StringRepeatLoopClaims
import Test262DataViewNumericScan
import Test262GlobalNames

/-! Fresh variables, bounded literal checks, then a reset to the
empty string and a counted while loop. The scanner carries the
line-terminator restriction on postfix increment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringRepeatLoop
open Objects
open Strings.Build (Method Fits copies copies_step copies_length copies_valid)
open StringScripts (World)
open Values (Number Text)

abbrev lexAll := DataViewNumericScan.lexAll
abbrev Tokens := List Lex.Kind

def close : Tokens → Option Tokens
  | .rp :: .semi :: t
  | .comma :: .text _ :: .rp :: .semi :: t => some t
  | _ => none

def direct (name : String) (base : Text) : Nat → Tokens → Option (List Probe × Tokens)
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word target ::
      .dot :: .word "repeat" :: .lp :: .decimal k :: .rp :: .comma :: arg :: t => do
    guard (target == name && k ≤ 128)
    let expected ← match arg with
      | .text s => some s
      | .word alias => if alias == name then some base else none
      | _ => none
    let (ps,rest) ← direct name base n (← close t)
    return (⟨k,expected⟩ :: ps,rest)
  | _,ts => some ([],ts)

def numeric : Tokens → Option (String × Nat × Tokens)
  | .word "var" :: .word x :: .gt :: .decimal n :: .semi :: rest => do
    guard (Realm.scriptIdentifier x)
    guard (decide (n ≤ 2^53))
    return (x,n,rest)
  | _ => none

def repeatBody (textName i count : String) : Tokens → Option (Text × Tokens)
  | .word "while" :: .lp :: .word a :: .logical .coalesce :: .word b :: .rp ::
    .lc :: .word dst :: .word "+=" :: .text step :: .semi :: .word update ::
    .question :: .semi :: .rc :: t => do
    guard (a == i && b == count && dst == textName && update == i)
    return (step,t)
  | _ => none

def finalCheck (textName count : String) : Tokens → Option Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .text s :: .dot ::
      .word "repeat" :: .lp :: .word n :: .rp :: .comma :: .word x :: t => do
    guard (n == count && x == textName)
    let [] ← close t | none
    return s
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word x :: .gt :: .text s :: .semi :: t => do
    guard (Realm.scriptIdentifier x)
    let (ps,.word reset :: .gt :: .text [] :: .semi :: t) ← direct x s t.length t | none
    guard (reset == x)
    let (i,0,t) ← numeric t | none
    let (bound,n,t) ← numeric t
    guard (x != i && x != bound && i != bound)
    let (block,t) ← repeatBody x i bound t
    return ⟨s,ps,block,← finalCheck x bound t,n⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map (·.kind))

end JsProof.Test262.StringRepeatLoop
