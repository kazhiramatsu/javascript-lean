import Test262UsingSyntaxAwait
import Test262IntrinsicTypeRules

/-!
The trailing var declarations have no initializers. Introduce both slots before reading using and store the string in let after the await checkpoint, if any. A private node models function-local var slots. Neither activation has any resource to dispose.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSyntax
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


def record (a : Bool) := ResourceEffect.realm (UsingOrder.hint a)

def scope (a : Bool) : ObjectId × World :=
  if a then (ResourcePromise.fresh 11 (record a)).2.allocate {}
  else (2,record a)

def split (a : Bool) (v w : Text) : Option Queue := do
  let (i,h) := scope a
  let env : Env := {scope:=i,family:=UsingOrder.hint a}
  let u ← GlobalVar.introduce i h (key "using")
  let t ← GlobalVar.introduce i u (key "let")
  guard (ResourceEffect.lookup env t "using" = some .undef)
  let q ← checkpoint a t
  let z ← GlobalVar.place i q.world (key "let") (.primitive (.text v))
  let value ← ResourceEffect.lookup env z "let"
  guard (value = .primitive (.text v))
  guard (IntrinsicType.typeOf (ResourceStack.callable z) value = .primitive (.text w))
  release a q z

def Split (a : Bool) (v w : Text) (out : Queue) : Prop :=
  let i := (scope a).1
  let h := (scope a).2
  let k := UsingOrder.hint a
  ∃ u t q z,
    GlobalVar.Introduced i false h (key "using") u ∧
    GlobalVar.Introduced i false u (key "let") t ∧
    ResourceStack.Reads k t i "using" .undef ∧
    Resumed a t q ∧
    GlobalVar.Placed i (ResourceStack.calls k) false q.world (key "let") (.primitive (.text v)) z ∧
    ResourceStack.Reads k z i "let" (.primitive (.text v)) ∧
    (∀ calls, IntrinsicType.typeOf calls (.primitive (.text v)) = .primitive (.text w)) ∧
    Released a q z out

theorem split_ok {a v w out} (ok : split a v w = some out) : Split a v w out := by
  obtain ⟨u,fst,rest⟩ := unpack ok
  obtain ⟨t,snd,rest⟩ := unpack rest
  obtain ⟨_,before,rest⟩ := unpack rest
  obtain ⟨q,suspended,rest⟩ := unpack rest
  obtain ⟨z,wrote,rest⟩ := unpack rest
  obtain ⟨value,read,rest⟩ := unpack rest
  obtain ⟨_,same,rest⟩ := unpack rest
  obtain ⟨_,compared,last⟩ := unpack rest
  cases gate.mp same
  exact ⟨u,t,q,z,GlobalVar.introduced fst false, GlobalVar.introduced snd false,
    (ResourceEffect.looked_up (gate.mp before)).2,resumed suspended,
    GlobalVar.placed _ wrote false,(ResourceEffect.looked_up read).2,
    fun _ => gate.mp compared,released last⟩

end JsProof.Test262.UsingSyntax
