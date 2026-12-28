import ObjectRegExpSplitOrigin
import ObjectStringSplitConversion
import Test262RegExpItems
import Test262RegExpSubstitution

/-! A literal keeps its internal source as well as the parsed matcher.
The constructor must see exactly that source and the canonical flags
with the sticky flag. The extra flag changes no capture or atom. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpParts
open Objects
open Values (Text Number)
open RegExpMatchAll (Matcher)
open RegExpProtocol (Instance)
open RegExpCore (Code)

structure Literal where
  pattern : Text
  parsed : RegExpSyntax.Literal
  deriving Lean.ToExpr

def literal (spelling : String) : Option Literal := do
  let pat ← RegExpSyntax.literal spelling
  let '/' :: xs := bytes spelling | none
  return ⟨(xs.takeWhile (fun c => c != '/')).map Char.toNat,pat⟩

def Literal.flags (literal : Literal) :=
  RegExpSplit.sticky (RegExpFlags.canonical literal.parsed.flags RegExpFlags.order)

def Literal.clone (literal : Literal) : Code := {literal.parsed.code with sticky := true}

theorem sticky (p : Literal) :
    p.clone.sticky = true ∧ p.clone.pattern = p.parsed.code.pattern ∧
    p.clone.captures = p.parsed.code.captures ∧ p.clone.fold = p.parsed.code.fold ∧
    p.clone.global = p.parsed.code.global := ⟨rfl,rfl,rfl,rfl,rfl⟩

def Literal.accepts (literal : Literal) (p flags : Text) :=
  decide (literal.pattern = p ∧ literal.flags = flags)

def Literal.code (literal : Literal) (m : Matcher) (i : ObjectId) : Option Code :=
  if m.id = i ∧ m.pattern = some literal.pattern ∧ m.flags = some literal.flags then
    some literal.clone
  else none

theorem recognized (p : Literal) (i : ObjectId) :
    p.code (RegExpConstructor.ready i p.pattern p.flags) i = some p.clone := by
  exact ite_eq_left ⟨rfl,rfl,rfl⟩

theorem uint_agrees (n : Number) :
    RegExpSplit.uint n = StringSplit.modulo (ArraySearch.truncate n) := by
  rw [RegExpSplit.uint]
  cases ArraySearch.truncate n <;> rfl

inductive Target where
  | direct (pattern : Literal)
  | borrowed (self : RegExpProtocol.Operand)
  deriving Lean.ToExpr

def Target.base : Target → RegExpProtocol.Target
  | .direct p => .literal p.parsed
  | .borrowed x => .borrowed x

def Target.source : Target → Option Literal
  | .direct p => some p
  | .borrowed _ => none

end JsProof.Test262.RegExpParts
