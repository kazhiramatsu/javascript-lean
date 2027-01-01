import FlowTemporalWorld
import Test262TemporalBuiltinPath

/-!
Introduce a local Script constant, test its temporal dead zone and read
the initialized object back. The lexical environment is local to the
binding expression, so these steps leave the Temporal world unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWorld
open Objects Objects.Temporal
open IntrinsicOwn (Reads)
open GeneratorMeta (V)
open Flow (Runs)
open GeneratorMeta (key)

variable {S : Type} {w t : World S} {sys : Machine S}

def binding (strict : Bool) (global : Object) (name : String) (i : ObjectId) : Code S Unit :=
  let mode := TopLevel.Goal.script strict
  let k := key name
  let env := TopLevel.Env.mk global []
  match env.declare mode k .constant with
  | none => .blocked "constant declaration failed"
  | some before =>
    seq (ensure (before.read mode k).isNone)
      (match before.initialize k (.object i) with
       | none => .blocked "constant initialization failed"
       | some after => ensure (decide (after.read mode k = some (.object i))))

theorem binding_ok (strict : Bool) (global : Object) (name : String) (i : ObjectId) :
    Runs sys (binding strict global name i) w () w := by
  obtain ⟨before,after,declared,early,init,ready,_⟩ := TemporalBuiltin.bound strict name i global
  unfold binding
  dsimp only
  rw [declared]
  dsimp only
  rw [early,init]
  dsimp only
  rw [ready]
  exact seq_iff.mpr ⟨_,ensure_iff.mpr ⟨rfl,rfl⟩,
    ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem binding_iff {strict : Bool} {global : Object} {i : ObjectId} {name : String} :
    Runs sys (binding strict global name i) w () t ↔
      TemporalBuiltin.Bound strict name i ∧ w = t := by
  constructor
  · intro ran
    exact ⟨TemporalBuiltin.bound _ _ _,
      (deterministic (binding_ok strict global name i) ran).2⟩
  · rintro ⟨_,rfl⟩
    exact binding_ok _ _ _ _

end JsProof.Test262.TemporalWorld
