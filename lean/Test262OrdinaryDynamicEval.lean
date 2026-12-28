import Test262OrdinaryDynamicConstruct

/-!
Global and declarative targets for direct eval. The value returned by a strict eval can escape through an explicit alias while its local binding stays private. A direct eval in a non-strict Script may publish a deletable global function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OrdinaryDynamic
open Objects (Object Descriptor)
open GeneratorMeta (key num str fn functionProto V unpack repack ascii)
open LexicalDynamic (Frame Body Generated call_eval invoke construct construct_iff callable
  created mapped freshRealm install globalAfter named declare put)
open FunctionAccess (Mode)
open Values (Text)

def expected (s : Site) (caller : Bool) (n : Nat) : Report :=
  if s.expectsSyntax then
    {global := freshRealm, completion := .undef, caught := some .syntaxError, guards := 1}
  else
    let g := if s.top then named s.id created else freshRealm
    let info := some (callable "anonymous")
    if s.invoke then
      let t := globalAfter g (.assign .evaluator n)
      {global := t, completion := .undef, metadata := info, bound := some created,
       activation := some ⟨t,some mapped⟩}
    else
      {global := g, completion := (if caller then str "use strict" else .undef),
       metadata := info, bound := some created}

theorem compiled (s : Site) (caller directive : Bool) (n : Nat) :
    compile s caller directive n = if directive = s.expectsSyntax then
      some (expected s caller n) else none := by
  cases s <;> cases directive <;> rfl

theorem compiled_iff {s caller directive n} :
    compile s caller directive n = some (expected s caller n) ↔
      directive = s.expectsSyntax := by
  rw [compiled]
  split
  · rename_i h; exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h; exact ⟨fun bad => (by cases bad),fun a => False.elim (h a)⟩

theorem untouched (caller : Bool) (n : Nat) :
    ∃ t, compile .topDeclaration caller false n = some t ∧
      t.global.own (key "eval") = some (.data LexicalDynamic.intrinsic true false true) ∧
      t.activation = none ∧ t.metadata = some (callable "anonymous") :=
  ⟨_,rfl,rfl,rfl,rfl⟩

/-- The outer assignment target has already been created. A strict
BindingIdentifier cannot be arguments, so the property is never installed. -/
def target := named "_13_1_41_s" (.object 20)

def bindFailure : Report :=
  {global := target, completion := .undef, caught := some .syntaxError, guards := 1}

def rejectName (caller directive : Bool) : Option Report := do
  guard ((caller || directive) && Runtime.Dynamic.strictReserved "arguments")
  pure bindFailure

theorem name_early (caller directive : Bool) :
    rejectName caller directive = some bindFailure ↔ caller = true ∨ directive = true := by
  rw [← Bool.or_eq_true,rejectName]
  cases (caller || directive)
  · constructor <;> intro h <;> cases h
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- When the expression returns its local function, a separate Script
binding stores that same object. A non-strict direct eval may additionally
create a deletable function binding on the global object. -/
structure Scope where
  global : Object
  localBinding : Option V

def introduce (strict : Bool) (g : Object) (v : V) : Option Scope := do
  if strict then pure ⟨g,some v⟩ else
    let g ← declare g (key "__funcA") true
    let g ← put g (key "__funcA") v
    pure ⟨g,none⟩

def Scope.resolve (s : Scope) : Option V := do
  match s.localBinding with
  | some v => pure v
  | none =>
    let some (.data v _ _ _) := s.global.own (key "__funcA") | none
    pure v

theorem introduced {g : Object} (fresh : g.own (key "__funcA") = none)
    (ext : g.extensible = true) (v : V) (strict : Bool) :
    ∃ s, introduce strict g v = some s ∧ s.resolve = some v ∧
      (if strict then s.global = g else
        s.global.own (key "__funcA") = some (.data v true true true)) ∧
      ∀ q, q ≠ key "__funcA" → s.global.own q = g.own q := by
  cases strict with
  | true => exact ⟨_,rfl,rfl,rfl,fun _ _ => rfl⟩
  | false =>
    obtain ⟨h,start,empty,keep⟩ := LexicalDynamic.declare_new fresh ext true
    obtain ⟨t,ok,write,unchanged⟩ := LexicalDynamic.assign_preserves empty v
    refine ⟨⟨t,none⟩,repack start (repack ok rfl),?_,write,?_⟩
    · unfold Scope.resolve
      dsimp only
      rw [write]
      rfl
    · exact fun q ne => (unchanged q ne).trans (keep q ne)

end JsProof.Test262.OrdinaryDynamic
