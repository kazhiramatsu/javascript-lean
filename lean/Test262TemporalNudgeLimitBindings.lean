import Test262TemporalNudgeLimitCheck

/-!
Model the three var bindings on a fresh projection of the Script global
object. Declaration instantiation precedes the three assignments. The
arrow reads those same locations, in either Script strictness mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNudgeLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Site Realm Live Ready Caught)
open TemporalPrecision (Pristine Bag Seen)
open TemporalRound (Point Held Created Converted)
open Objects.Temporal.Options (Field Measure Step)
open GeneratorMeta (ascii key V)
open Objects.Temporal.NudgeLimit (largest Failed)
open TopLevel (Env globalWrite)
variable {p : Program} {a b : Point} {r : Realm} {fn i j k : ObjectId}
variable {S : Type} {strict : Bool} {w t z h : World S}

def ScriptVars (strict : Bool) (i j k : ObjectId) :=
  let goal := TopLevel.Goal.script strict
  let root : Env := ⟨{},[]⟩
  ∃ s t u v y z,
    root.declare goal (key "from") .variable = some s ∧
    s.declare goal (key "to") .variable = some t ∧
    t.declare goal (key "options") .variable = some u ∧
    u.read goal (key "from") = some .undef ∧
    u.read goal (key "to") = some .undef ∧
    u.read goal (key "options") = some .undef ∧
    u.assign goal (key "from") (.object i) = some v ∧
    v.assign goal (key "to") (.object j) = some y ∧
    y.assign goal (key "options") (.object k) = some z ∧
    z.read goal (key "from") = some (.object i) ∧
    z.read goal (key "to") = some (.object j) ∧
    z.read goal (key "options") = some (.object k)

theorem bindings (strict : Bool) (i j k : ObjectId) : ScriptVars strict i j k := by
  let x := globalWrite ⟨{},[]⟩ (key "from") .undef
  let y := globalWrite x (key "to") .undef
  let z := globalWrite y (key "options") .undef
  let a := globalWrite z (key "from") (.object i)
  let b := globalWrite a (key "to") (.object j)
  let c := globalWrite b (key "options") (.object k)
  exact ⟨x,y,z,a,b,c,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TemporalNudgeLimit
