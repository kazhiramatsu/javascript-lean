import Test262SwitchScopeRead

/-!
A fresh Script var creates an enumerable writable non-configurable property. Multiple empty var declarations require no additional initialization. Global lexical x remains distinct from the projected object record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open GeneratorMeta (key)
open JsProof.Objects (Object)

-- Projection of the fresh Global Object to the queried var, excluding
-- all separately declared probes. A top-level let is declarative.
def globalObject (mode : Mode) (s : Store) : Object :=
  let slot := Objects.Descriptor.data (.primitive s.outer) true true false
  match mode with
  | .evaluated => {properties := [(key "x",slot)]}
  | .bare => {properties := [(key "f",slot)]}
  | .lexical _ => {}

theorem declaration_only (site : Site) (s : Store) :
    Stmt.eval site .varF s = some (none,s) := rfl

theorem bare_defined {p : Program} (kind : p.mode = .bare) (ok : Observed p) :
    ∃ t, Trace p.actions .undef p.mode.start .undef t ∧
      globalObject p.mode t = globalObject p.mode p.mode.start ∧
      (globalObject p.mode t).own (key "f") = some (.data .undef true true false) ∧
      (globalObject p.mode t).own (key "x") = none := by
  obtain ⟨t,ran,hit,_⟩ := ok
  refine ⟨t,ran,?_⟩
  rw [kind]
  rw [complete,kind] at hit
  change (_ && decide (t.outer = .undef)) = true at hit
  rw [Bool.and_eq_true,decide_eq_true_eq] at hit
  simp only [globalObject,hit.2]
  exact ⟨rfl,rfl,rfl⟩

theorem object_lexical (v s) :
    (globalObject (.lexical v) s).own (key "x") = none := rfl

theorem object_var (s : Store) :
    (globalObject .evaluated s).own (key "x") =
      some (.data (.primitive s.outer) true true false) := rfl

theorem clash {i text s t} (hit : direct (.lexical i) text s = some t) : False := by
  obtain ⟨x,⟨_,inst⟩,_⟩ := performed hit
  change ScopeEval.Instantiated false [["x"]] "x" .caller at inst
  cases inst with
  | caller forbidden => exact forbidden (.here (.head _))

end JsProof.Test262.SwitchScope
