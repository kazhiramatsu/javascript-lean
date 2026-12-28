import Test262OrdinaryDynamicEval

/-!
A declaration-only eval returns undefined. A final identifier expression returns the newly declared function. Test the correct binding outside eval and retain its descriptor. Both modes preserve the alias identity.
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

def decl : Object := fn functionProto "__funcA" 1

def aliasKey := key "funcA"
def nameKey := key "__funcA"

def prelude (aliasing : Bool) :=
  if aliasing then declare freshRealm aliasKey false else some freshRealm

def evalEnd (aliasing : Bool) (s : Scope) : Option (Object × V) := do
  let completion ← if aliasing then s.resolve else pure Objects.Value.undef
  let g ← if aliasing then put s.global aliasKey completion else pure s.global
  pure (g,completion)

def projected (aliasing strict : Bool) : Option (Object × V) := do
  let g ← prelude aliasing
  let s ← introduce strict g created
  evalEnd aliasing s

def publish (aliasing strict : Bool) : Object :=
  let g := if aliasing then named "funcA" created else freshRealm
  if strict then g else g.put nameKey (.data created true true true)

theorem exact_projection (aliasing strict : Bool) :
    projected aliasing strict = some
      (publish aliasing strict,if aliasing then created else .undef) := by
  cases aliasing <;> cases strict <;> rfl

theorem alias_return (strict : Bool) :
    ∃ g, projected true strict = some (g,created) ∧
      g.own aliasKey = some (.data created true true false) ∧
      g.own nameKey = if strict then none else some (.data created true true true) := by
  cases strict <;> exact ⟨_,rfl,rfl,rfl⟩

theorem identity (v : V) :
    let body : FunctionReturn.Frame := FunctionReturn.enter false ["__arg"] [v]
    body.get "__arg" = some v := by rfl

/-- The type guard reads the Script global after direct eval has exited.
If its unaliased binding is private, the read is unsupported here. -/
def inspect (aliasing strict : Bool) (want : Text) : Option Report := do
  let (g,_) ← projected aliasing strict
  let some (.data f _ _ _) := g.own (if aliasing then aliasKey else nameKey) | none
  guard (f = created)
  if decide (want = ascii "function") then
    pure {global := g, completion := .undef, metadata := some decl,
          bound := some f, guards := 1}
  else none

def declaration (aliasing strict : Bool) : Report :=
  {global := publish aliasing strict, completion := .undef, metadata := some decl,
   bound := some created, guards := 1}

theorem declared (aliasing strict : Bool) (want : Text) :
    inspect aliasing strict want =
      if (aliasing || !strict) && decide (want = ascii "function") then
        some (declaration aliasing strict) else none := by
  cases aliasing <;> cases strict <;> rfl

end JsProof.Test262.OrdinaryDynamic
