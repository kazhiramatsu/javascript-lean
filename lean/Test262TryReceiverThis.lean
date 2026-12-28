import Test262TryCatchDeclaration
import ObjectCallbackFrames

/-!
Evaluation of e() uses a declarative reference. Its this argument is undefined even when the value was obtained from a member before throwing. Non-strict OrdinaryCallBindThis then selects the global object. Only successful ordinary writes are in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryReceiver
open TryCatch (World State V calls property key)
open JsProof.Objects (Value ArrayCallback.bindThis ArrayCallback.BindsThis)
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)

def noBox : Objects.Assign.Boxing State := fun _ _ => none

def put (h : World) (i : Nat) (x : String) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set calls h i (key x) v (.object i) h.nodes.length | none
  pure t

theorem put_iff {h t i x v} :
    put h i x v = some t ↔
    Objects.Set calls h i (key x) v (.object i) h.nodes.length (.normal true,t) := by
  rw [Objects.set_iff]
  constructor
  · intro ok
    obtain ⟨⟨status,u⟩,hit,eq⟩ := unpack ok
    cases status with
    | normal b =>
      cases b with
      | true => cases eq;exact hit
      | false => cases eq
    | _ => cases eq
  · intro ok;exact repack ok rfl

structure Write where
  name : String
  value : Text
  deriving Lean.ToExpr

def Write.valueOf (w : Write) := Value.primitive (.text w.value)

def Write.dispatch (w : Write) (strict : Bool) (arg : V) (s : World) : Option World := do
  let (.object i,h) ← Objects.ArrayCallback.bindThis noBox 1 strict s arg | none
  put h i w.name w.valueOf

def Write.Executed (w : Write) (strict : Bool) (arg : V) (s t : World) :=
  ∃ i h, Objects.ArrayCallback.BindsThis noBox 1 s strict arg (.object i) h ∧
    Objects.Set calls h i (key w.name) w.valueOf (.object i) h.nodes.length (.normal true,t)

theorem dispatch_iff {w : Write} {strict arg s t} :
    w.dispatch strict arg s = some t ↔ w.Executed strict arg s t := by
  constructor
  · intro ok
    obtain ⟨⟨receiver,h⟩,bound,ok⟩ := unpack ok
    cases receiver with
    | object i => exact ⟨i,h,Objects.ArrayCallback.bindThis_iff.mp bound,put_iff.mp ok⟩
    | _ => cases ok
  · rintro ⟨i,h,bound,store⟩
    exact repack (Objects.ArrayCallback.bindThis_iff.mpr bound) (put_iff.mpr store)

theorem direct (w : Write) (s t : World) :
    w.Executed false .undef s t ↔
      Objects.Set calls s 1 (key w.name) w.valueOf (.object 1) s.nodes.length (.normal true,t) := by
  rw [←dispatch_iff,←put_iff]
  rfl

theorem method (w : Write) (s t : World) (strict : Bool) :
    w.Executed strict (.object 2) s t ↔
      Objects.Set calls s 2 (key w.name) w.valueOf (.object 2) s.nodes.length (.normal true,t) := by
  rw [←dispatch_iff,←put_iff]
  cases strict <;> rfl

theorem strict_no_receiver (w : Write) (s t : World) :
    ¬w.Executed true .undef s t := by
  rw [←dispatch_iff]
  intro hit;cases hit

end JsProof.Test262.TryReceiver
