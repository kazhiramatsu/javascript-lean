import Test262GeneratorMetaRealm

/-!
BlockDeclarationInstantiation and the optional B.3.2 steps for a fresh conflict-free global environment or a zero-argument function. The legacy variable starts initialized to undefined. A block function closure exists on entry, independently of whether a transfer bypasses its declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open GeneratorMeta (key num str fn functionProto V)

inductive Home where
  | script
  | procedure
  deriving Lean.ToExpr, DecidableEq

inductive Alias where
  | absent
  | undefinedValue
  | installed
  deriving DecidableEq

/-- The two ordinary, uncalled function objects have distinct identities.
Observe their names, arities and the global binding attributes only. -/
def innerId : Nat := 3
def outerId : Nat := 4

def innerFn := fn functionProto "IN_DO_FUNC" 0
def outerFn := fn functionProto "OUT_FUNC" 0

theorem function_metadata :
    innerId ≠ outerId ∧
    innerFn.own (key "name") = some (.data (str "IN_DO_FUNC") false false true) ∧
    outerFn.own (key "name") = some (.data (str "OUT_FUNC") false false true) ∧
    innerFn.own (key "length") = some (.data (num 0) false false true) ∧
    outerFn.own (key "length") = some (.data (num 0) false false true) :=
  ⟨by decide,rfl,rfl,rfl,rfl⟩

structure Scope where
  home : Home
  legacy : Alias
  lexical : Option Nat := none
  reached : Bool := false
  deriving DecidableEq

def extra (strict annex : Bool) := !strict && annex

def instantiate (home : Home) (legacy : Bool) : Scope :=
  ⟨home,if legacy then .undefinedValue else .absent,none,false⟩

def Scope.enter (env : Scope) := {env with lexical := some innerId}
def Scope.leave (env : Scope) := {env with lexical := none}

/-- Only evaluating the declaration publishes the lexical object. -/
def Scope.evaluate (env : Scope) : Option Scope := do
  let some id := env.lexical | none
  guard (id = innerId)
  let copy := match env.legacy with
    | .absent => Alias.absent
    | _ => .installed
  pure {env with legacy := copy,reached := true}

def Alias.value : Alias → Option V
  | .absent => none
  | .undefinedValue => some .undef
  | .installed => some (.object innerId)

def Scope.global (env : Scope) : Objects.Object :=
  match env.home with
  | .procedure => {}
  | .script =>
    let h := ({} : Objects.Object).put (key "OUT_FUNC") (.data (.object outerId) true true false)
    match env.legacy.value with
    | none => h
    | some v => h.put (key "IN_DO_FUNC") (.data v true true false)

theorem global_alias (env : Scope) :
    env.global.own (key "IN_DO_FUNC") =
      match env.home with
      | .procedure => none
      | .script => env.legacy.value.map fun v => .data v true true false := by
  obtain ⟨home,legacy,_,_⟩ := env
  cases home <;> cases legacy <;> rfl

theorem global_function (env : Scope) :
    env.global.own (key "OUT_FUNC") =
      match env.home with
      | .procedure => none
      | .script => some (.data (.object outerId) true true false) := by
  obtain ⟨home,legacy,_,_⟩ := env
  cases home <;> cases legacy <;> rfl

theorem skip (home extension) :
    (instantiate home extension).enter.lexical = some innerId ∧
    (instantiate home extension).enter.leave = instantiate home extension :=
  ⟨rfl,rfl⟩

theorem publish (home extension) :
    (instantiate home extension).enter.evaluate =
      some ⟨home,if extension then .installed else .absent,some innerId,true⟩ := by
  cases extension <;> rfl

theorem strict_excludes (annex : Bool) (home) :
    (instantiate home (extra true annex)).legacy = .absent := rfl

end JsProof.Test262.JumpBlock
