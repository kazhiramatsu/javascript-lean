import Test262GeneratorMetaRealm
import Test262StringPatternCallbackBody

/-! The top-level declaration is instantiated before the two var
initializers. The global ordinary binding leads to the same function
identity at each callback. All other calls keep the RegExp library. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternCallback
open Objects
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringPatternBorrow (initial)
open StringPatternReplace (Ops)
open StringScripts (World)

structure Declaration where
  name : String
  body : Body
  deriving Lean.ToExpr

def fn := initial.nodes.length
def node (d : Declaration) := GeneratorMeta.fn functionPrototype d.name 0
  [GeneratorMeta.link (fn+1) true]

def parent := StringScripts.proto 0 [(key "constructor",BoxedBrand.link fn)]

def binding (d : Declaration) : RegExpMatch.Lookup :=
  ⟨globalId,key d.name,.object fn⟩

def assign (d : Declaration) (o : Object) :=
  TopLevel.globalWrite ⟨o,[]⟩ (key d.name) (.object fn)

def install (d : Declaration) : Option World := do
  let o := (initial.node globalId).getD {}
  guard (decide (o.own (key d.name) = none) && o.extensible)
  let h := ((initial.allocate (node d)).2.allocate parent).2
  return h.setNode globalId (assign d o).target

def Installed (d : Declaration) (h : World) :=
  ∃ o, initial.node globalId = some o ∧ o.own (key d.name) = none ∧ o.extensible = true ∧
    h = ((initial.allocate (node d)).2.allocate parent).2.setNode globalId (assign d o).target ∧
    initial.node fn = none ∧ h.node fn = some (node d) ∧ h.node (fn+1) = some parent ∧
    (∀ strict, (assign d o).read (.script strict) (key d.name) = some (.object fn))

theorem installed (ok : install d = some h) : Installed d h := by
  let o := (initial.node globalId).getD {}
  obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp ok
  have inside := GeneratorMeta.guarded valid
  rw [Bool.and_eq_true] at inside
  cases done
  exact ⟨o,rfl,of_decide_eq_true inside.1,inside.2,rfl,rfl,rfl,rfl,
    fun strict => TopLevel.read_script (env := ⟨o,[]⟩) rfl strict (.object fn)⟩

def extend (old : Ops) (d : Declaration) : Ops :=
  let base := old.exec.strings.conversion
  {old with
    exec.strings.conversion.callable := fun h f =>
      if f = .object fn then decide (h.node fn = some (node d)) else base.callable h f
    exec.strings.conversion.call := fun h f self args =>
      if f = .object fn then
        if h.node fn = some (node d) then applyBody d.body h self args else none
      else base.call h f self args}

theorem callable {h : World} (old : Ops) (held : h.node fn = some (node d)) :
    RegExpReplace.callable (extend old d) h (.object fn) = true := by
  change (if (Objects.Value.object fn) = .object fn then decide (h.node fn = some (node d))
    else old.exec.strings.conversion.callable h (.object fn)) = true
  rw [ite_eq_left rfl,decide_eq_true held]

theorem entered {h : World} (old : Ops) (held : h.node fn = some (node d)) :
    (extend old d).exec.strings.conversion.call h (.object fn) self args =
      applyBody d.body h self args := by
  dsimp only [extend]
  rw [ite_eq_left rfl,ite_eq_left held]

theorem fallback (old : Ops) (d : Declaration) (h : World) (other : f ≠ .object fn) :
    RegExpReplace.callable (extend old d) h f = RegExpReplace.callable old h f ∧
    ∀ self args, (extend old d).exec.strings.conversion.call h f self args =
      old.exec.strings.conversion.call h f self args := by
  dsimp only [RegExpReplace.callable,extend]
  exact ⟨ite_eq_right other,fun _ _ => ite_eq_right other⟩

end JsProof.Test262.StringPatternCallback
