import Test262StringEditionEffects
import ObjectStringLiteralPattern
import ObjectStringSplit

/-! Post-PR intrinsic calls on a primitive pattern. Literal RegExp
observations project only index, input, and the capture-free Array.
A matchAll iterator is exhausted by Array.from. A failed search or
missing required match is outside the observed-success fragment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEdition
open Objects
open Strings
open Values (Text Number Datum)

structure Hit where
  index : Nat
  subject : Text
  elements : List Text
  deriving Repr, Lean.ToExpr, DecidableEq

def hit (s q : Text) (i : Nat) : Hit := ⟨i,s,[q]⟩

inductive Observation where
  | text (s : Text)
  | index (n : Nat)
  | first (value : Hit)
  | all (values : List Hit) (length : Nat)
  | pieces (values : List Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def splitLimit : Datum → Option Nat
  | .undef => some (Splitting.limit none)
  | .number n => match ArraySearch.truncate n with
    | .natural k => some (Splitting.limit (some k))
    | _ => none
  | _ => none

theorem split_small (ok : n < 4294967296) :
    splitLimit (.number (.ofNat n)) = some n := by
  obtain ⟨exact,limit⟩ := Splitting.small_limit ok
  rw [splitLimit,exact]
  exact congrArg some limit

def replaced (m : Replacement.Mode) (s q : Text) (extra : Datum) : Option Observation := do
  let t ← StringReplace.convert extra
  return .text (← StringReplace.build m s q t)

def hasLiteral (s q : Text) :=
  if LiteralPattern.accepts q then
    match Replacement.positions .once s q with
    | [i] => some i
    | _ => none
  else none

def observe (a : Call) (q : Text) : Option Observation :=
  match a.method with
  | .replace => replaced .once a.subject q a.extra
  | .replaceAll => replaced .all a.subject q a.extra
  | .search => Observation.index <$> hasLiteral a.subject q
  | .matching => (fun i => Observation.first (hit a.subject q i)) <$> hasLiteral a.subject q
  | .matchAll =>
    if LiteralPattern.accepts q then
      let indices := Replacement.positions .all a.subject q
      some (.all (indices.map (hit a.subject q)) indices.length)
    else none
  | .split =>
    (fun n => Observation.pieces (Splitting.split a.subject (some q) n)) <$> splitLimit a.extra

def Replaces (m : Replacement.Mode) (s q : Text) (extra : Datum) (out : Observation) : Prop :=
  ∃ template w,
    StringScripts.codec.asText (.primitive extra) = some (.normal template) ∧
    Replacement.Replaced m s q template w ∧ Text.Representable w ∧ out = .text w

def Observed (a : Call) (q : Text) (out : Observation) : Prop :=
  let s := a.subject
  match a.method with
  | .replace => Replaces .once s q a.extra out
  | .replaceAll => Replaces .all s q a.extra out
  | .search =>
    ∃ i, LiteralPattern.accepts q = true ∧ LiteralPattern.Attempts s q .once 0 [i] ∧
      out = .index i
  | .matching =>
    ∃ i, LiteralPattern.accepts q = true ∧ LiteralPattern.Attempts s q .once 0 [i] ∧
      out = .first (hit s q i)
  | .matchAll =>
    ∃ is, LiteralPattern.accepts q = true ∧ LiteralPattern.Attempts s q .all 0 is ∧
      out = .all (is.map (hit s q)) is.length
  | .split =>
    ∃ n fields, splitLimit a.extra = some n ∧ Splitting.Split s (some q) n fields ∧
      out = .pieces fields

theorem replaces (ok : replaced m s q extra = some out) : Replaces m s q extra out := by
  obtain ⟨template,render,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,built,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨template,w,(StringReplace.converted render).1,(StringReplace.built built).1,
    (StringReplace.built built).2,rfl⟩

theorem found (ok : hasLiteral s q = some i) :
    LiteralPattern.accepts q = true ∧ LiteralPattern.Attempts s q .once 0 [i] := by
  rw [hasLiteral] at ok
  split at ok
  next yes =>
    split at ok
    next eq => cases ok;exact ⟨yes,(LiteralPattern.positions_iff yes).mp eq⟩
    next => cases ok
  next => cases ok

theorem observed (ok : observe a q = some out) : Observed a q out := by
  rw [observe] at ok
  dsimp only [Observed]
  cases method : a.method <;> rw [method] at ok
  case replace => exact replaces ok
  case replaceAll => exact replaces ok
  case search | matching =>
    obtain ⟨i,yes,rfl⟩ := Assign.map_some ok
    exact ⟨i,(found yes).1,(found yes).2,rfl⟩
  case matchAll =>
    dsimp only at ok
    split at ok
    next yes => cases ok;exact ⟨_,yes,(LiteralPattern.positions_iff yes).mp rfl,rfl⟩
    next => cases ok
  case split =>
    obtain ⟨n,limit,rfl⟩ := Assign.map_some ok
    exact ⟨n,_,limit,Splitting.selected ..,rfl⟩

end JsProof.Test262.StringEdition
