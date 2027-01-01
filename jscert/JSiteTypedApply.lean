import JSiteTyped

/-!
A well-typed operator has a finite family of possible codes. For each
overload the operand cleanliness is independent of the call's success.
The conversion and specification branches merely build a pending request.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem numericUnary (f : E .t_unary) (x : E .t_number)
    (hf : f.val.ok = true) (hx : x.val.ok = true) : Safe (F.apply_2 f x) := by
  obtain ⟨key,e,hk⟩ := Stored.typed f.property hf
  obtain ⟨n,eq⟩ := Stored.typed x.property hx
  exact total_apply_2 f x hf hx n eq key e hk

theorem numericBinary (f : E .t_math) (x y : E .t_number)
    (hf : f.val.ok = true) (hx : x.val.ok = true) (hy : y.val.ok = true) :
    Safe (F.apply_3 f x y) := by
  obtain ⟨m,e⟩ := Stored.typed x.property hx
  obtain ⟨n,eq⟩ := Stored.typed y.property hy
  exact total_apply_3 f x y hf hx hy m e n eq (Stored.typed f.property hf).1

theorem integerBinary (f : E .t_bits) (x y : E .t_int)
    (hf : f.val.ok = true) (hx : x.val.ok = true) (hy : y.val.ok = true) :
    Safe (F.alt2 f x y) := by
  obtain ⟨m,e⟩ := Stored.typed x.property hx
  obtain ⟨n,eq⟩ := Stored.typed y.property hy
  exact total_alt2 f x y hf hx hy m e n eq (Stored.typed f.property hf).1

theorem applyRequest {f x : T} (hf : f.ok = true) (hx : x.ok = true)
    (name : ∃ k, f = atom k ∧ k ∈ unaryFns) :
    (op {} "apply" [f,x]).ok = true := by
  apply calcOp (k:="apply") (xs:=[f,x]) r82 (by simp [hf,hx])
  obtain ⟨k,rfl,hk⟩ := name
  cases x
  case val v => exact convOK hk v
  all_goals simp [unaryFns] at hk
  all_goals rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    change (T.node _ _).ok = true <;> simp [T.ok,absent,atom] at hx ⊢ <;> assumption

theorem convertRequest (f : E .t_conv) (x : E .t_value)
    (hf : f.val.ok = true) (hx : x.val.ok = true) : Safe (F.alt0 f x) :=
  safe _ (applyRequest hf hx (Stored.typed f.property hf))

theorem intRequest (f : E .t_specfn) (x : E .t_value)
    (hf : f.val.ok = true) (hx : x.val.ok = true) : Safe (F.alt1 f x) :=
  safe _ (applyRequest hf hx (Stored.typed f.property hf))

end JsProof.JSCert.Typed.Total.Site
