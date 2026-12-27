import Test262ForOfScopeProbe

/-!
Closure observations for an arbitrary pair of values. Defaults and
the body resolve the fresh iteration binding. Head closures retain the
uninitialized one. Without an x in the pattern all probes share the var.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
inductive Place where
  | absent | beforeArray | insideArray
  deriving Lean.ToExpr

def lexical (outside inside : Atom) (place : Place) (checks : List Probe) : Experiment :=
  match place with
  | .absent => ⟨outside,.absent,⟨true,1⟩,false,some ([.constant inside],.capture),checks⟩
  | .beforeArray => ⟨outside,.absent,⟨true,1⟩,true,some ([.constant inside],.capture),checks⟩
  | .insideArray => ⟨outside,.beforeLet,⟨true,2⟩,false,
      some ([.constant inside,.capture .probeType],.capture),checks⟩

def early (outside : Atom) (checks : List Probe) : Experiment :=
  ⟨outside,.afterLet,⟨true,0⟩,true,none,checks⟩

def shared (original replacement : Atom) (eval : Bool) (checks : List Probe) : Experiment :=
  if eval then
    ⟨original,.beforeVar,⟨false,0⟩,false,
      some ([.evalVar replacement,.capture .returning],.capture),checks⟩
  else
    ⟨original,.beforeVar,⟨false,1⟩,false,
      some ([.capture .returning],.reassign replacement),checks⟩

theorem lexical_split (outside inside place checks) :
    (perform (lexical outside inside place checks)).call .decl = some (.normal inside) ∧
    (perform (lexical outside inside place checks)).call .body = some (.normal inside) ∧
    (perform (lexical outside inside place checks)).call .current = some (.normal outside) := by
  cases place <;> exact ⟨rfl,rfl,rfl⟩

theorem inside_tdz (outside inside checks) :
    (perform (lexical outside inside .insideArray checks)).call .before = some (.normal outside) ∧
    (perform (lexical outside inside .insideArray checks)).call .expr = some .referenceError ∧
    (perform (lexical outside inside .beforeArray checks)).call .expr = some .referenceError :=
  ⟨rfl,rfl,rfl⟩

theorem empty_tdz (outside checks) :
    (perform (early outside checks)).call .before = some (.normal outside) ∧
    (perform (early outside checks)).call .expr = some .referenceError ∧
    (perform (early outside checks)).memory.locals = [] := ⟨rfl,rfl,rfl⟩

/-- Neither a binding named _ nor __ shadows x. A var initializer in
the body or the permitted direct eval therefore updates the outer
binding even for closures created before the write. -/
theorem shared_var (x y eval checks site) :
    (perform (shared x y eval checks)).call site = some (.normal y) := by
  cases eval <;> cases site <;> rfl

theorem eval_default (x y : Atom) (checks : List Probe) :
    (perform (shared x y true checks)).decl.isSome = true ∧
    (evaluate (temporary globals false) (prepare (shared x y true checks)) (.evalVar y)).1 =
      .undef := ⟨rfl,rfl⟩

end JsProof.Test262.ForOf.Lexical
