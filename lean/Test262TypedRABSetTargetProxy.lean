import Test262TypedRABSetTargetSyntax
import Test262CompoundArithmetic
import ObjectProxyDispatch

/-!
A Symbol property key encountered during GetMethod(@@iterator) is
passed to the proxy's get trap. The argument of new Error is evaluated
first. Its string-plus-symbol addition itself raises TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Trap

open ObjectBox (World State)
open JsProof.Test262.Compound (arithmetic calculate)

def iterator := Symbols.Constant.iterator.id

def handler : Object := {properties:=[(key "get",.fresh (.object 2))]}
def world : World := ⟨[{},handler,{},{}],{}⟩

def reject : Calls ObjectBox.State := fun _ _ _ h => (.typeError,h)

def value : Key → V
  | .symbol id => .symbol id
  | .string s => .primitive (.text s)

def message (h : World) (k : Key) := calculate .add h (.primitive (.text prefixText)) (value k)

abbrev Raise := World → Text → Outcome ObjectBox.State V

def hooks (raise : Raise) : Proxies.Hooks ObjectBox.State :=
  {Proxies.inert with
    link := fun _ i => if i = 0 then .live 3 1 else .ordinary
    lookup := fun h i method =>
      if method = .read then
        match Objects.get reject h i (key "get") (.object i) h.nodes.length with
        | some (.normal (.object f),t) => (.normal (some f),t)
        | _ => (.normal none,h)
      else (.normal none,h)
    read := fun h f self target k receiver =>
      if f = 2 ∧ self = 1 ∧ target = 3 ∧ receiver = .object 0 then
        match message h k with
        | some (.typeError,t) => (.typeError,t)
        | some (.normal (.primitive (.text s)),t) => raise t s
        | _ => (.normal .undef,h)
      else (.normal .undef,h)}

structure Interrupted : Prop where
  property : Get reject world 1 (key "get") (.object 1) world.nodes.length
      (.normal (.object 2),world)
  dispatch : ∀ raise, (hooks raise).lookup world 1 .read = (.normal (some 2),world)
  computes : Objects.Compound.Calculated arithmetic .add world
      (.primitive (.text prefixText)) (.symbol iterator) (.typeError,world)
  call : ∀ raise, (hooks raise).read world 2 1 3 (.symbol iterator) (.object 0) = (.typeError,world)
  abrupt : ∀ raise, Proxies.get (hooks raise) reject world 0 (.symbol iterator) (.object 0) =
      some (.typeError,world)

theorem interrupted : Interrupted :=
  ⟨get_iff.mpr rfl,fun _ => rfl,Objects.Compound.calculate_iff.mp rfl,fun _ => rfl,fun _ => rfl⟩

theorem length_is_different :
    message world Assign.lengthKey =
      some (.normal (.primitive (.text (prefixText ++ Assignments.ascii "length"))),world) := rfl

end Trap
end JsProof.Test262.TypedRABSetTarget
