import ObjectStringReplace
import Test262StringPosition

/-! Primitive calls in an unmodified realm. The direct receiver must
be a String. No search operand has a RegExp brand or a replace hook.
Replacement values are primitive and thus never callable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringReplace
open Objects
open Strings.Replacement
open Values (Datum Text)

def name : Mode → String
  | .once => "replace"
  | .all => "replaceAll"

def method : String → Option Mode
  | "replace" => some .once
  | "replaceAll" => some .all
  | _ => none

def Listed (m : Mode) :=
  Properties.Method.mk ["String","prototype"] (name m) (name m) 2 ∈ Properties.standard "String"

theorem listed (m : Mode) : Listed m := by
  cases m with
  | once => exact StringPosition.listed 32 rfl
  | all => exact StringPosition.listed 33 rfl

abbrev Env := List (String × Datum)

def lookup (env : Env) (localName : String) :=
  (env.find? (fun binding => binding.1 == localName)).map Prod.snd

inductive Atom where
  | value (d : Datum)
  | read (localName : String)
  deriving Repr, Lean.ToExpr

def Atom.eval (env : Env) : Atom → Option Datum
  | .value d => some d
  | .read id => lookup env id

structure Application where
  mode : Mode
  receiver : Atom
  search : Atom
  replacement : Atom
  deriving Repr, Lean.ToExpr

def convert (d : Datum) : Option Text := do
  let .normal s ← StringScripts.codec.asText (.primitive d) | none
  return s

theorem converted (ok : convert d = some s) :
    StringScripts.codec.asText (.primitive d) = some (.normal s) ∧ Text.Representable s := by
  obtain ⟨c,hit,finish⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal =>
    cases finish
    refine ⟨hit,?_⟩
    obtain ⟨v,_,rest⟩ := Assign.bind_some_iff.mp hit
    split at rest
    next allowed => cases rest;exact Strings.allowed_iff.mp allowed
    next => cases rest
  | _ => cases finish

def build (m : Mode) (s q t : Text) : Option Text := do
  let indices := positions m s q
  -- Bound expansion before allocating possible copies of long prefixes.
  if s.length + indices.length * t.length * max 1 s.length ≤ 65536 then
    let w := assemble s q t 0 indices
    if Strings.allowed w then return w else none
  else none

theorem built (ok : build m s q t = some w) :
    Replaced m s q t w ∧ Text.Representable w := by
  dsimp only [build] at ok
  split at ok
  next =>
    split at ok
    next allowed =>
      cases ok
      exact ⟨apply_iff.mp rfl,Strings.allowed_iff.mp allowed⟩
    next => cases ok
  next => cases ok

def Application.run (env : Env) (a : Application) : Option Text := do
  let .text s ← a.receiver.eval env | none
  let search ← a.search.eval env
  let replacement ← a.replacement.eval env
  if Strings.allowed s then
    let q ← convert search
    let t ← convert replacement
    build a.mode s q t
  else none

def Applied (env : Env) (a : Application) (w : Text) : Prop :=
  ∃ s search replacement q t,
    Listed a.mode ∧ a.receiver.eval env = some (.text s) ∧ Text.Representable s ∧
    a.search.eval env = some search ∧ a.replacement.eval env = some replacement ∧
    StringScripts.codec.asText (.primitive search) = some (.normal q) ∧
    StringScripts.codec.asText (.primitive replacement) = some (.normal t) ∧
    Text.Representable q ∧ Text.Representable t ∧
    Replaced a.mode s q t w ∧ Text.Representable w

theorem applied (ok : Application.run env a = some w) : Applied env a w := by
  obtain ⟨r,recv,rest⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | text s =>
    obtain ⟨x,readSearch,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨y,readReplace,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next valid =>
      obtain ⟨q,query,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨t,template,output⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨want,safe⟩ := converted query
      obtain ⟨pattern,small⟩ := converted template
      exact ⟨s,x,y,q,t,listed _,recv,Strings.allowed_iff.mp valid,
        readSearch,readReplace,want,pattern,safe,small,built output⟩
    next => cases rest
  | _ => cases rest

end JsProof.Test262.StringReplace
