import Test262StringUnusedFlagsCheck

/-! The restricted header declares two ordinary variables and the
target. Global declaration instantiation precedes the assignments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringUnusedFlags
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringNormalArgument (method found)
open RegExpTemplate (Frame library)
open StringProtocolOverride (site missing)

structure Program where
  code : String
  number : Nat
  info : String
  label : Text
  name : String
  rows : List Row
  deriving Lean.ToExpr

def Program.names (p : Program) := [p.code,p.info,p.name]

def run (p : Program) : Option World := do
  let h ← declare StringProtocolOverride.initial p.names
  let v ← place h p.code (number p.number)
  let u ← place v p.info (text p.label)
  loop p.name u p.rows

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ h v u w, (∀ strict, Declared strict StringProtocolOverride.initial p.names h) ∧
    Placed h p.code (number p.number) v ∧ Placed v p.info (text p.label) u ∧ Ran p.name u p.rows w

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some w =>
    obtain ⟨h,a,b⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨v,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨u,e,f⟩ := Assign.bind_some_iff.mp d
    exact ⟨h,v,u,w,declared a,placed c,placed e,ran f⟩

end JsProof.Test262.StringUnusedFlags
