import JSourceNestedWitness

/-!
The retained spellings distinguish all input strings. A supplementary
character starts with a high surrogate, which cannot be the code unit
of a single BMP character in a Lean String.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def encoding (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat - 65536)/1024,56320 + (c.toNat - 65536)%1024]

theorem encoding_cancel {a b : Char} {xs ys : List Nat}
    (h : encoding a ++ xs = encoding b ++ ys) : a = b ∧ xs = ys := by
  have av := a.valid
  have bv := b.valid
  change a.toNat < 55296 ∨ 57343 < a.toNat ∧ a.toNat < 1114112 at av
  change b.toNat < 55296 ∨ 57343 < b.toNat ∧ b.toNat < 1114112 at bv
  unfold encoding at h
  split at h <;> split at h <;>
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
  · exact ⟨Char.toNat_inj.mp h.1,h.2⟩
  · omega
  · omega
  · exact ⟨Char.toNat_inj.mp (by omega),h.2.2⟩

theorem encoding_injective (a b : List Char)
    (same : a.flatMap encoding = b.flatMap encoding) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c cs =>
      rw [List.flatMap_cons,encoding] at same
      split at same <;> cases same
  | cons c cs ih =>
    cases b with
    | nil =>
      rw [List.flatMap_cons,encoding] at same
      split at same <;> cases same
    | cons d ds =>
      rw [List.flatMap_cons,List.flatMap_cons] at same
      obtain ⟨rfl,tail⟩ := encoding_cancel same
      exact congrArg (c :: ·) (ih _ tail)

theorem origin_injective {a b : String}
    (same : (Binding.origin a).val = (Binding.origin b).val) : a = b := by
  change T.val (.primitive (.text (a.toList.flatMap encoding))) =
    T.val (.primitive (.text (b.toList.flatMap encoding))) at same
  injection same with val
  injection val with prim
  injection prim with text
  exact String.toList_inj.mp (encoding_injective _ _ text)

def spelling (owner : T) := ((slot owner "object_code_").atN 0).atN 1

theorem stored {s : T} {fn : Pipe.Ref} (h : Pipe.Body s fn p) :
    spelling (getObj s fn.val) = (Binding.origin p.text).val := by
  rw [spelling,h.body,Binding.functionBody,(Binding.declarations p.cmds).body (Binding.origin_ok _)]
  rfl

theorem recover {s : T} {fns : List Pipe.Ref} (a : Pipe.Resident s fns ps)
    (b : Pipe.Resident s fns qs) : ps.map Package.text = qs.map Package.text := by
  induction a generalizing qs with
  | nil => cases b; rfl
  | cons l _ ih =>
    cases b with
    | cons r rest =>
      rw [List.map_cons,List.map_cons,ih rest,origin_injective ((stored l).symm.trans (stored r))]

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.encoding_cancel
#print axioms JsProof.JSCert.Source.Nested.encoding_injective
#print axioms JsProof.JSCert.Source.Nested.origin_injective
#print axioms JsProof.JSCert.Source.Nested.stored
#print axioms JsProof.JSCert.Source.Nested.recover
