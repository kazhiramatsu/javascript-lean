import Test262LexicalDynamicBody

/-!
ES2025 §§11.2, 14.11.1 and 20.2.1.1.1. A dynamically created body inherits no strictness from its caller. A lexically nested function inherits its enclosing strictness. A string inside the new function is inert until its enclosing code is actually invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithStrict
open Objects
open GeneratorMeta (key num str functionProto)

inductive Body where
  | scope
  | lexical (ownDirective : Bool) (nested : Body)
  | literal (argument : Values.Text)
  deriving Lean.ToExpr

def forbidden (strict : Bool) : Body → Bool
  | .scope => strict
  | .lexical d b => forbidden (strict || d) b
  | .literal _ => false

inductive Prohibited : Bool → Body → Prop where
  | direct : Prohibited true .scope
  | enclosed : Prohibited (s || d) b → Prohibited s (.lexical d b)

theorem forbidden_iff {s b} : forbidden s b = true ↔ Prohibited s b := by
  induction b generalizing s with
  | scope =>
    constructor
    · intro h
      change s = true at h
      cases h
      exact .direct
    · intro h
      cases h
      rfl
  | lexical d b ih =>
    rw [forbidden,ih]
    constructor
    · exact Prohibited.enclosed
    · intro h
      cases h with | enclosed h => exact h
  | literal =>
    constructor
    · intro h; cases h
    · intro h; cases h

structure Generated where
  metadata : Object
  strict : Bool
  body : Body

def create (_callerStrict directive : Bool) (b : Body) : Except Runtime.Error Generated :=
  if forbidden directive b then .error .syntaxError
  else .ok ⟨LexicalDynamic.callable "anonymous",directive,b⟩

theorem rejected {s d b} : create s d b = .error .syntaxError ↔ Prohibited d b := by
  rw [← forbidden_iff,create]
  cases forbidden d b
  · constructor <;> intro h <;> cases h
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem created {s d b f} : create s d b = .ok f ↔ ¬Prohibited d b ∧
    f = ⟨LexicalDynamic.callable "anonymous",d,b⟩ := by
  rw [← forbidden_iff,create]
  cases forbidden d b
  · constructor
    · intro h; cases h; exact ⟨Bool.false_ne_true,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  · constructor
    · intro h; cases h
    · exact fun h => False.elim (h.1 rfl)

theorem metadata {s d b f} (ok : create s d b = .ok f) :
    f.metadata.prototype = some functionProto ∧
    f.metadata.own (key "name") = some (.data (str "anonymous") false false true) ∧
    f.metadata.own (key "length") = some (.data (num 0) false false true) := by
  rw [(created.mp ok).2]
  exact ⟨rfl,rfl,rfl⟩

theorem independent (caller d b) : create caller d b = create false d b := rfl

theorem inert (s d text) : create s d (.literal text) =
    .ok ⟨LexicalDynamic.callable "anonymous",d,.literal text⟩ := rfl

theorem inherits {b d} (h : Prohibited true b) (s) :
    create s true (.lexical d b) = .error .syntaxError :=
  rejected.mpr (.enclosed h)

end JsProof.Test262.WithStrict
