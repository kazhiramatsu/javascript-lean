import Test262DescriptorView
import ObjectGlobalBindingRules
import ObjectForInExact

/-! Scripts may create an own global var named hasOwnProperty while
continuing to use the inherited method on unrelated receivers. In
the ordinary fresh Script realm those operations are disjoint. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChain
open Objects
open DescriptorScripts (Store State Statement ordinary normalObject)
open Assignments (ascii)

def shadow := "InternalOwnFlag"
def globalKey := Key.string (ascii "hasOwnProperty")
def startup : TopLevel.Env := {target := normalObject}

def Shadowed (strict : Bool) (value : Objects.Value) :=
  ∃ start finish,
    startup.declare (.script strict) globalKey .variable = some start ∧
    start.read (.script strict) globalKey = some .undef ∧
    start.target.own globalKey = some (TopLevel.varProperty .undef) ∧
    start.assign (.script strict) globalKey value = some finish ∧
    finish.read (.script strict) globalKey = some value ∧
    finish.target.own globalKey = some (TopLevel.varProperty value) ∧
    finish.target.prototype = startup.target.prototype ∧
    ∀ other, other ≠ globalKey → finish.target.own other = startup.target.own other

theorem shadowed (strict : Bool) (value : Objects.Value) : Shadowed strict value :=
  TopLevel.script_shadow (env := startup) (key := globalKey) rfl rfl rfl strict value

theorem allocate_child {h : Store} (ok : ordinary h i = true) :
    DescriptorScripts.create h (.object i) .undef =
      some (.normal (.object h.nodes.length),(h.allocate { prototype := some i }).2) := by
  have noArray : h.extra.arrays.contains i = false := by
    cases value : h.extra.arrays.contains i with
    | false => rfl
    | true =>
      simp only [ordinary,value,Bool.or_true,Bool.true_or] at ok
      cases ok
  rw [DescriptorScripts.create,ok]
  change DescriptorScripts.withPrototype h (some i) .undef = _
  rw [DescriptorScripts.withPrototype]
  have absent : (some i).any h.extra.arrays.contains = false := noArray
  rw [absent]
  rfl

theorem child_inherits {h : Store} (ok : ordinary h i = true) :
    ∃ j t, DescriptorScripts.create h (.object i) .undef = some (.normal (.object j),t) ∧
      h.node j = none ∧ t.node j = some { prototype := some i } ∧
      ∀ q o, h.node q = some o → t.node q = some o :=
  ⟨_,_,allocate_child ok,h.allocate_fresh {prototype := some i},h.node_allocate {prototype := some i},
    fun _ _ old => Heap.allocate_preserves old _⟩

abbrev Branch := Values.Text × String

inductive Item where
  | regular (s : Statement)
  | loop (index obj : String) (conditions : List Branch)
  deriving Lean.ToExpr, Repr

end JsProof.Test262.PrototypeChain
