import Test262RegExpNameAccessRun
import Test262RegExpNameScan

/-! A receiver is a literal, a parenthesized literal, or an intrinsic
RegExp call on one or two string literals. Keep omitted flags distinct
from the empty string. Both result and message are literal values. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameAccess.Parser
open Values (Text)
open RegExpNameScan (Reader)
open RegExpNameCreate (Source)
open RegExpNamePattern (compile)

def source (direct : Bool) (s : Text) (flags : Option Text) : Option Source := do
  let q : Source := ⟨direct,⟨s,flags⟩⟩
  guard (compile s q.args.code).isSome
  return q

def receiver : Reader Source
  | .literal s f :: tail => do return (← source true s (some f),tail)
  | .lp :: .literal s f :: .rp :: tail => do return (← source true s (some f),tail)
  | .word "RegExp" :: .lp :: .text s :: .rp :: tail => do
    return (← source false s none,tail)
  | .word "RegExp" :: .lp :: .text s :: .comma :: .text f :: .rp :: tail => do
    return (← source false s (some f),tail)
  | _ => none

def endAssert : Reader Unit
  | .rp :: .semi :: tail => some ((),tail)
  | .comma :: .text _ :: .rp :: .semi :: tail => some ((),tail)
  | _ => none

def field (token : RegExpNameScan.Kind) : Option Text := do
  let name ← RegExpNameScan.property token
  guard (Objects.RegExpIdentifier.decode false name).isSome
  return name

theorem field_valid (ok : field token = some name) :
    ∃ k, Objects.RegExpIdentifier.Denotes false name k := by
  obtain ⟨raw,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  cases eq : Objects.RegExpIdentifier.decode false raw with
  | none => rw [eq] at rest;cases rest
  | some k =>
    rw [eq] at rest
    cases rest
    exact ⟨k,Objects.RegExpIdentifier.decode_iff.mp eq⟩

end JsProof.Test262.RegExpNameAccess.Parser
