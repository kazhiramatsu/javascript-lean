import Test262UpdateEnvNativeText
import Test262CompoundEnv

/-!
Sloppy update of the initial global eval property. No eval code executes.
The only conversion hook is the intrinsic function's toString, which
returns a NativeFunction rendering supplied as a parameter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)

namespace Builtin

def function : Object := (ObjectBox.functionObject 1).put (key "name")
  (.data (str "eval") false false true)
def global : Object :=
  {prototype := some ObjectBox.Brand.ordinary.prototype,
    properties := [(key "eval",.data (.object 24) true false true)]}

def start : World := ((Update.initial.allocate function).2.allocate global).2
def nan : V := .primitive (.number .nan)
def finish : World := start.setNode 25 (global.put (key "eval") (.data nan true false true))

def binding : Context State := {context false CompoundEnv.unsupported with
  name := GeneratorMeta.ascii "eval"}

def holder : Record := .object 25 false

def conversion (s : Text) : Conversion.Operations State :=
  { Update.conversion [] with
    call := fun h method receiver args =>
      match method,receiver,args with
      | .object 23,.object 24,[] => some (.normal (.primitive (.text s)),h)
      | _,_,_ => Update.call [] h method receiver args }

def numeric : V → Option (Objects.Completion V)
  | .primitive (.text txt) => do
    let n ← NumericText.evaluate (NumericText.parse (NumericText.trim txt))
    return .normal (.primitive (.number n))
  | other => Compound.numeric other

def actions (text : Text) : Objects.Update.Actions State (Option Record) Record where
  resolve h := Objects.Compound.Env.resolve binding h [holder]
  read := Objects.Compound.Env.read binding
  arithmetic := {Compound.arithmetic with conversion := conversion text, numeric}
  sum := Compound.ArithmeticNumber.sum
  write := Objects.Compound.Env.write binding

def exampleText : Text := GeneratorMeta.ascii "function eval() { [native code] }"

theorem text_primitive (s : Text) :
    Conversion.Exotic.run (conversion s) 11 start (some .number) (.object 24) =
      some (.normal (.primitive (.text s)),start) := by rfl

theorem convert {s : Text} (m : 117 ∈ s) :
    Objects.Update.toNumeric (actions s) start (.object 24) = some (.normal nan,start) := by
  unfold Objects.Update.toNumeric Objects.Compound.convert
  change Objects.Compound.chain
    (Conversion.Exotic.run (conversion s) 11 start (some .number) (.object 24)) _ = _
  rw [text_primitive]
  change ((NumericText.evaluate (NumericText.parse (NumericText.trim s))).bind (fun n =>
      some (Objects.Completion.normal (Value.primitive (.number n))))).map
      (fun v => (v,start)) = _
  rw [Native.malformed m]
  rfl

theorem no_eval {s : Text} (m : 117 ∈ s) (op : Operation) :
    Objects.Update.Executes (actions s) op start (.normal nan,finish) := by
  refine Objects.Update.normal_iff.mpr
    ⟨some holder,start,holder,.object 24,start,nan,start,nan,rfl,rfl,
      Objects.Compound.convert_iff.mp (convert m),?_,rfl,?_⟩
  · cases op with | mk dir pos => cases dir <;> rfl
  · cases op with | mk dir pos => cases pos <;> rfl

theorem any_native (before after : Text) (op : Operation) :
    Objects.Update.run (actions (before ++ GeneratorMeta.ascii "function" ++ after)) op start =
      some (.normal nan,finish) :=
  Objects.Update.run_iff.mpr (no_eval (Native.keyword before after) op)

theorem example_ok : 117 ∈ exampleText := .tail _ (.head _)

theorem retained :
    Search finish 25 (key "eval") 1 (some ⟨25,.data nan true false true⟩) :=
  search_iff.mpr rfl

end Builtin
end JsProof.Test262.UpdateEnv
