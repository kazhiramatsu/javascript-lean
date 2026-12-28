import Test262RegExpOutputRun

/-! Constructor and literal operands are parsed independently of
expected outputs. The optional test expression has a discarded
completion and consumes its entire statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpOutput
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open Objects.RegExpFault (Input)
open RegExpSetSite (Literal)

def legal (x : Input) := (compile x.pattern x.code).isSome

def construct : Reader Input
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .rp :: ts => do
    let q : Input := ⟨s,none⟩
    guard (legal q)
    return (q,ts)
  | .word "new" :: .word "RegExp" :: .lp :: .text s :: .comma :: .text f :: .rp :: ts => do
    let q : Input := ⟨s,some f⟩
    guard (legal q)
    return (q,ts)
  | _ => none

def literal (name : String) : Option Literal := do
  let '/' :: cs := bytes name | none
  let s := cs.takeWhile (fun c => c != '/')
  let '/' :: fs := cs.dropWhile (fun c => c != '/') | none
  let q : Literal := ⟨s.map Char.toNat,fs.map Char.toNat⟩
  guard (!s.isEmpty && (compile q.pattern q.flags).isSome)
  return q

def prior : Reader Prior
  | .lp :: .word name :: .rp :: .dot :: .word "test" :: .lp :: .text s ::
      .rp :: .semi :: rest => do return (some (← literal name,s),rest)
  | ts => some (none,ts)

def argument : Reader (Option Text)
  | .dot :: .word "exec" :: .lp :: .rp :: .lb :: .decimal 0 :: .rb :: .semi :: ts =>
    some (none,ts)
  | .dot :: .word "exec" :: .lp :: .text s :: .rp :: .lb :: .decimal 0 :: .rb :: .semi :: ts =>
    some (some s,ts)
  | _ => none

def close : Tokens → Option Tokens
  | .rp :: .semi :: ts | .comma :: .text _ :: .rp :: .semi :: ts => some ts
  | _ => none

def tests (name : String) : Nat → Tokens → Option (List Comparison)
  | _,[] => some []
  | n+1,.word "assert" :: .dot :: .word fn :: .lp :: .word x :: .comma :: .text s :: ts => do
    guard (x = name ∧ (fn = "sameValue" ∨ fn = "notSameValue"))
    return ⟨decide (fn = "sameValue"),s⟩ :: (← tests name n (← close ts))
  | _,_ => none

def equation : Reader Comparison
  | .equal true false :: .text s :: .semi :: ts => some (⟨true,s⟩,ts)
  | .word "!==" :: .text s :: .semi :: ts => some (⟨false,s⟩,ts)
  | _ => none

end JsProof.Test262.RegExpOutput
