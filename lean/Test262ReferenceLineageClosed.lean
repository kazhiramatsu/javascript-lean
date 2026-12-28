import Test262ReferenceLineageRealm

/-!
Model both allowed realms for the normative optional __proto__ accessor. An existing setter throws on refusal even in sloppy code. Without it, ordinary creation on a nonextensible receiver fails and only strict PutValue throws. The catch is followed by an actual prototype query in every branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceLineage
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)


namespace Closed

def lock (strict : Bool) : Assignment.Env.Right Unit := fun h _ => do
  let t ← method strict "preventExtensions" 17 h
  let (i,u) := t.allocate ordinary
  let (.normal true,w) ← Objects.Integrity.ordinary.prevent u i | none
  pure (.normal (.object i),w)

def init (strict legacy : Bool) : Option World := do
  let t ← put "x" (lock strict) (initial legacy ["x","y"]) strict
  put "y" empty t strict

def ready (legacy : Bool) :=
  let g := (globalObject.put (key "x") (cell (.object 20))).put (key "y") (cell (.object 21))
  let h := ((initial legacy).setNode 0 g).allocate {ordinary with extensible := false}
  (h.2.allocate ordinary).2

/-- The sentinel is rejected by caught. The only accepted abrupt
completion is an actual TypeError from the setter or PutValue. -/
def invoke : Calls Unit := fun id receiver args h =>
  match id,args with
  | 15,[v] => (Prototypes.legacySetter Proxies.inert h receiver v).getD (.throwValue .undef,h)
  | _,_ => (.throwValue .undef,h)

def assign (strict : Bool) (h : World) : Option (Outcome Unit Unit) := do
  let (.object i,t) ← read "x" strict h | none
  let (y,u) ← read "y" strict t
  (Objects.set invoke u i Prototypes.legacyKey y (.object i) u.nodes.length).map
    (Objects.Compound.setResult strict)

def caught (strict : Bool) (h : World) : Option (Bool × World) := do
  let (completion,t) ← assign strict h
  match completion with
  | .normal () => pure (false,t)
  | .typeError => pure (true,t)
  | .throwValue _ => none

def observe (strict : Bool) (h : World) : Option World := do
  let h ← method strict "getPrototypeOf" 16 h
  let (x,t) ← read "x" strict h
  let (.normal proto,u) ← Lineage.objectGet box t x | none
  let (.object 2,w) ← read "Object" strict u | none
  let (value,z) ← get w 2 (key "prototype")
  guard (GeneratorMeta.strict proto value)
  pure z

def run (strict legacy : Bool) : Option (Bool × World) := do
  let h ← init strict legacy
  let (error,t) ← caught strict h
  pure (error,← observe strict t)

theorem setter {h : World} {i o j} (node : h.node i = some o)
    (different : some j ≠ o.prototype) (closed : o.extensible = false) :
    Prototypes.set h i (some j) = some (.normal false,h) ∧
      invoke 15 (.object i) [.object j] h = (.typeError,h) := by
  have denied : Prototypes.set h i (some j) = some (.normal false,h) := by
    rw [Prototypes.set,node]
    simp only [different,closed,ite_false,Bool.false_eq_true]
  have fault : Prototypes.legacySetter Proxies.inert h (.object i) (.object j) =
      some (.typeError,h) :=
    (Prototypes.refusal ((Prototypes.ordinary h i (some j)).trans denied)).2.2
  rw [invoke,fault]
  exact ⟨denied,rfl⟩

theorem route (legacy : Bool) :
    let h := ready legacy
    Objects.Set invoke h 20 Prototypes.legacyKey (.object 21) (.object 20) h.nodes.length
      ((if legacy then .typeError else .normal false),h) := by
  cases legacy <;> exact Objects.set_iff.mpr rfl

theorem resolved (strict legacy : Bool) :
    init strict legacy = some (ready legacy) ∧
    caught strict (ready legacy) = some (legacy || strict,ready legacy) ∧
    observe strict (ready legacy) = some (ready legacy) :=
  by cases strict <;> cases legacy <;> exact ⟨rfl,rfl,rfl⟩

theorem preserved (strict legacy : Bool) :
    run strict legacy = some (legacy || strict,ready legacy) ∧
    (ready legacy).node 20 = some {prototype := some 1,extensible := false} ∧
    (ready legacy).node 21 = some ordinary := by
  obtain ⟨setup,caught,obs⟩ := resolved strict legacy
  exact ⟨repack setup (repack caught (repack obs rfl)),rfl,rfl⟩

end Closed

end JsProof.Test262.ReferenceLineage
