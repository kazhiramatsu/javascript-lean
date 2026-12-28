import Test262RegExpCompileCoercionCall

/-! Every operand is resolved before the conversions start. Their
only effects are fresh literal allocation and the error allocation
inside a running conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileCoercion
open Objects
open Values (Text)
open RegExpRecompile (Machine)
open RegExpSetSite (Literal)
open RegExpMatch (Lookup)

inductive Operand where
  | poison | symbol | absent
  | text (s : Text)
  deriving Lean.ToExpr

def get (s : Setup) (k : Sites) (m : Machine) : Operand → Option Objects.Value
  | .poison => if (RegExpBirth.lookup s.poison k.poison).check m.heap then
      some (.object k.poison) else none
  | .symbol => if (RegExpCompileGuard.symbolRef s.symbol).check m.heap then
      some (.symbol RegExpCompileGuard.localId) else none
  | .absent => some .undef
  | .text text => some (.primitive (.text text))

inductive Read (s : Setup) (k : Sites) (m : Machine) : Operand → Objects.Value → Prop where
  | poison : (RegExpBirth.lookup s.poison k.poison).Read m.heap →
      Read s k m .poison (.object k.poison)
  | symbol : (RegExpCompileGuard.symbolRef s.symbol).Read m.heap →
      Read s k m .symbol (.symbol RegExpCompileGuard.localId)
  | absent : Read s k m .absent .undef
  | text : Read s k m (.text text) (.primitive (.text text))

theorem read (ok : get s k m x = some v) : Read s k m x v := by
  cases x with
  | absent => cases ok;exact .absent
  | text => cases ok;exact .text
  | poison =>
    rw [get] at ok
    split at ok
    next hit => cases ok;exact .poison (Lookup.read hit)
    next => cases ok
  | symbol =>
    rw [get] at ok
    split at ok
    next hit => cases ok;exact .symbol (Lookup.read hit)
    next => cases ok

def receiver (s : Setup) (k : Sites) (m : Machine) :
    Option Literal → Option (ObjectId × Machine)
  | some x => RegExpRecompile.allocate m false x
  | none => if (RegExpBirth.lookup s.subject k.subject).check m.heap then
      some (k.subject,m) else none

inductive Receiver (s : Setup) (k : Sites) (m : Machine) :
    Option Literal → ObjectId → Machine → Prop where
  | literal : RegExpRecompile.Allocated m false x i t → Receiver s k m (some x) i t
  | bound : (RegExpBirth.lookup s.subject k.subject).Read m.heap → Receiver s k m none k.subject m

theorem received (ok : receiver s k m x = some (i,t)) : Receiver s k m x i t := by
  cases x with
  | some => exact .literal (RegExpRecompile.allocated ok)
  | none =>
    rw [receiver] at ok
    split at ok
    next hit => cases ok;exact .bound (Lookup.read hit)
    next => cases ok

end JsProof.Test262.RegExpCompileCoercion
