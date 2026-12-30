import Test262RegExpTextReader
import RegExpPropertyData0

/-! RegExp literal syntax with the ASCII and Script=Han property
escapes. Both letters of the full-Unicode modes share this subgrammar.
The Han property and the ASCII property use distinct UCD entries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecSlice
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpSteps (ops)
open RegExpBorrowedText (Compiled pattern alphabet)
open RegExpCore (Pattern)
open JsProof.RegExp.Property.UCD (item0)

def ascii := RegExpTable.character item0.table false

theorem ascii_exact (valid : c < 0x110000) :
    ascii.accepts false c = true ↔ JsProof.RegExp.Property.Atom.accepts
      ⟨item0.table,false⟩ c :=
  RegExpTable.exact_escape (by decide) valid

def property := [92,112,123] ++ RegExpProperty.spelling "ASCII" ++ [125]

theorem entry : "ASCII" ∈ item0.names := .head _

def body (full : Bool) (s : Text) :=
  if full = true ∧ s = property then some (Pattern.one ascii)
  else pattern full s

def full : Text → Option Bool
  | [] => some false
  | [117] | [118] => some true
  | _ => none

def compile (r : Literal) : Option Compiled := do
  let u ← full r.flags
  let p ← body u (alphabet ⟨false,u⟩ r.raw)
  return ⟨⟨p,0,false,false,false⟩,u⟩

theorem compiled (ok : compile r = some c) :
    full r.flags = some c.full ∧
    body c.full (alphabet ⟨false,c.full⟩ r.raw) = some c.code.pattern ∧
    c.code.captures = 0 ∧ c.code.global = false ∧
    c.code.sticky = false ∧ c.code.fold = false := by
  obtain ⟨u,flags,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,hit,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨flags,hit,rfl,rfl,rfl,rfl⟩

theorem identical (s : Text) : compile ⟨s,[117]⟩ = compile ⟨s,[118]⟩ := rfl

end JsProof.Test262.RegExpExecSlice
