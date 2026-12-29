import Test262StringCodeAlias
import Test262StringRegExpDescriptor

/-! Define a throwing getter on a fresh object. The target is
independent of the arguments of subsequent String calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace JsProof.Test262.StringCodeGetter
open Objects
open PrimitiveHome (key)
open StringScripts (World getter proto)
open StringRegExp (hooks attributes)
open Values (Text)

def initial : World :=
  let global := proto 0 [GeneratorMeta.hidden "String" (.object 35) true,
    GeneratorMeta.hidden "Symbol" (.object 39) true, GeneratorMeta.hidden "Object" (.object 40) true]
  let h := StringCodes.initial.setNode 34 global
  {h with nodes := h.nodes ++ [
    GeneratorMeta.fn 38 "Object" 1
      [GeneratorMeta.hidden "defineProperty" (.object 41) true, GeneratorMeta.link 0 false],
    GeneratorMeta.fn 38 "defineProperty" 3]}

def target := initial.nodes.length
def declared (name : String) :=
  StringCalls.remember name (.object target) (initial.allocate (proto 0)).2

def Bound (name : String) :=
  (declared name).extra.read name = some (.object target) ∧
    initial.node target = none ∧ (declared name).node target = some (proto 0) ∧
    Get getter (declared name) 34 (key "Object") (.object 34) 3
      (.normal (.object 40),declared name) ∧
    Get getter (declared name) 40 (key "defineProperty") (.object 40) 3
      (.normal (.object 41),declared name) ∧
    Constructors.Binds (Properties.standard "Object") ["Object","defineProperty"]
      ⟨["Object"],"defineProperty","defineProperty",3⟩

theorem bound (name : String) : Bound name := by
  refine ⟨?_,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩
  change (do
    let b ← ([StringScripts.Binding.mk name (.object target) false].find? (fun x => x.name == name))
    if b.counter then
      guard ((declared name).extra.count name ≤ 9007199254740991)
      return .primitive (.number (.ofNat ((declared name).extra.count name)))
    return b.value) = some (.object target)
  rw [List.find?_cons, show (name == name) = true from decide_eq_true rfl]
  rfl

def getterId := target + 2

def descriptor (name : String) := attributes (declared name) .throwing

def define (name : String) (k : Text) :=
  let a := descriptor name
  Objects.Properties.defineProperty .object hooks a.2 3 (.object target)
    (.string k) (.object a.1)

def Defined (name : String) (k : Text) (t : World) :=
  let a := descriptor name
  Bound name ∧
  OwnCheck.Probe.Keyed StringCalls.ops.conversion StringCalls.ops.toPrimitive
    a.2 (.primitive (.text k)) (.normal (.string k),a.2) ∧
  ∃ d before after,
    Objects.Properties.toDescriptor hooks a.2 3 (.object a.1) = some (.normal d,a.2) ∧
    d.valid = true ∧ a.2.node target = some before ∧
    Objects.Properties.Applied before (.string k) d after ∧ t.node target = some after ∧
    t = a.2.setNode target after ∧ after.prototype = before.prototype ∧
    ∀ q, q ≠ .string k → after.own q = before.own q

theorem defined (ok : define name k = some (.normal (.object target),t)) : Defined name k t := by
  obtain ⟨d,u,before,after,desc,valid,hit,applied,node,eq⟩ :=
    Objects.Properties.successful_definition (hooks:=hooks) (h:=(descriptor name).2)
      (fuel:=3) (v:=.object (descriptor name).1) (k:=.string k) ok
  have unchanged : Objects.Properties.toDescriptor hooks (descriptor name).2 3
      (.object (descriptor name).1) =
      some (.normal { getter := some (some getterId) },(descriptor name).2) := rfl
  rw [unchanged] at desc
  cases desc
  exact ⟨bound name,OwnCheck.Probe.toKey_iff.mp rfl,_,_,_,unchanged,valid,hit,applied,node,
    eq,applied.frame.1,applied.frame.2.2⟩

end JsProof.Test262.StringCodeGetter
