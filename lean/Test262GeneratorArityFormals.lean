import Test262GeneratorMetaRealm
import Test262FunctionMetadataFacts

/-!
ECMA-262 (2025) ExpectedArgumentCount. Keep a binding pattern as
one trailing rest parameter. Destructuring the actual argument array
belongs to the call and never happens while reading the function's
own length or name. All function kinds share the descriptor projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorArity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open FunctionMetadata (FunctionValue State Request Path Member Label Command Transition ascii number)
open Defaults (Formal)

inductive Pattern where
  | single (id : String)
  | array (ids : List String)
  | object (ids : List String)
  deriving Repr, Lean.ToExpr

def Pattern.names : Pattern → List String
  | .single x => [x]
  | .array xs | .object xs => xs

structure Formals where
  ordinary : List Formal
  rest : Option Pattern
  deriving Repr, Lean.ToExpr

def Formals.names (ps : Formals) :=
  ps.ordinary.map (·.name) ++ ((ps.rest.map Pattern.names).getD [])

def Formals.valid (ps : Formals) :=
  decide ps.names.Nodup && decide (ps.names.length ≤ 32)

/-- The recursive rules are phrased from the left so the first
initializer stops the scan even when more regular parameters follow. -/
inductive Expected : Formals → Nat → Prop where
  | empty : Expected ⟨[],none⟩ 0
  | rest : Expected ⟨[],some r⟩ 0
  | default : Expected ⟨⟨x,some v⟩::ps,r⟩ 0
  | plain : Expected ⟨ps,r⟩ n → Expected ⟨⟨x,none⟩::ps,r⟩ (n+1)

theorem counted (ps : Formals) : Expected ps (Defaults.arity ps.ordinary) := by
  obtain ⟨fs,r⟩ := ps
  induction fs with
  | nil => cases r; exact .empty; exact .rest
  | cons f fs ih =>
    obtain ⟨x,i⟩ := f
    cases i
    · exact .plain ih
    · exact .default

theorem Expected.unique {ps n} (h : Expected ps n) :
    Defaults.arity ps.ordinary = n := by
  induction h with
  | empty | rest | default => rfl
  | plain _ ih => exact congrArg Nat.succ ih

theorem count_iff {ps n} : Expected ps n ↔ Defaults.arity ps.ordinary = n := by
  constructor
  · exact Expected.unique
  · rintro rfl; exact counted _

inductive Kind where
  | function | generator | arrow
  deriving Repr, Lean.ToExpr

structure Signature where
  kind : Kind
  asynchronous : Bool
  name : Option String
  formals : Formals
  deriving Repr, Lean.ToExpr

def Kind.project : Kind → FunctionMetadata.Kind
  | .function => .regular
  | .generator => .generator
  | .arrow => .arrow

def Signature.project (sig : Signature) : FunctionValue :=
  ⟨sig.kind.project,sig.name,sig.formals.ordinary,true⟩

theorem descriptor {sig : Signature} {n} (h : Expected sig.formals n)
    (hint : Text) :
    (sig.project.slots hint .data).own (key "length") =
      some (.data (num n) false false true) := by
  have ok := FunctionMetadata.slots_length sig.project hint .data
  have eq : Defaults.arity sig.project.parameters = n := h.unique
  rw [eq] at ok
  exact ok

theorem independent (sig : Signature) (hint : Text) (r : Option Pattern) :
    let other := {sig with formals := {sig.formals with rest:=r}}
    (sig.project.slots hint .data).own (key "length") =
       (other.project.slots hint .data).own (key "length") ∧
    (sig.project.slots hint .data).own (key "name") =
       (other.project.slots hint .data).own (key "name") := ⟨rfl,rfl⟩

theorem shared (sig : Signature) (hint : Text) :
    sig.project.slots hint .data =
      ({sig with asynchronous:=!sig.asynchronous} : Signature).project.slots hint .data := rfl
end JsProof.Test262.GeneratorArity
