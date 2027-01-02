import JSourceCallTreeSyntaxExact

/-!
A callee returning a constant masks value differences at its input.
Arguments keep both values. A receiver read can instead trade places
with an identity application without any change to the final state.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

open Pipe (keep produce)

def swapLeft (q : Code) : Code := .call produce [.input,q]
def swapRight (q : Code) : Code := .call produce [q,.input]

theorem produce_name : Invariant.Name (Binding.origin produce.text).val :=
  (read_iff.mp (show read produce.text = some produce from by kernel_rfl)).2

theorem keep_name : Invariant.Name (Binding.origin keep.text).val :=
  (read_iff.mp (show read keep.text = some keep from by kernel_rfl)).2

theorem valid_swaps (ok : Valid q) : Valid (swapLeft q) ∧ Valid (swapRight q) :=
  ⟨⟨produce_name,(by decide : 2 ≤ 10^10),trivial,ok,trivial⟩,
    ⟨produce_name,(by decide : 2 ≤ 10^10),ok,trivial,trivial⟩⟩

theorem distinct_syntax (cfg : Input) (ok : Valid (.call p args)) :
    (expression (swapLeft (.call p args))).val ≠ (expression (swapRight (.call p args))).val := by
  obtain ⟨l,r⟩ := valid_swaps ok
  intro eq
  have names := (recover cfg).1 _ l _ r eq
  simp [swapLeft,swapRight,raw,spellings] at names

theorem public_match (ok : Valid q) :
    compare (raw (swapLeft q)) (raw (swapRight q)) = some .equivalent := by
  obtain ⟨l,r⟩ := valid_swaps ok
  exact (checked (parse_iff.mpr ⟨rfl,l⟩) (parse_iff.mpr ⟨rfl,r⟩)).mpr ((form_iff _ _).mpr
    (fun _ => rfl))

theorem private_iff (cfg : Input) (entry : Nested.Entry st cx n x) (ok : Valid q) :
    ∃ a b, Nested.ReturnsAt cfg st cx (expression (swapLeft q)) a (Flow.flag true) ∧
      Nested.ReturnsAt cfg st cx (expression (swapRight q)) b (Flow.flag true) ∧
      Pipeline.Visible st.val a.val b.val ∧ (a = b ↔ value x q = x) := by
  obtain ⟨l,r⟩ := valid_swaps ok
  obtain ⟨a,first⟩ := evaluate cfg entry l
  obtain ⟨b,second⟩ := evaluate cfg entry r
  exact ⟨a,b,first.returns,second.returns,Pipeline.visible first.prior second.prior,
    first.exchanged second l⟩

theorem same_store (cfg : Input) (entry : Nested.Entry st cx n x) :
    let id := Tree.call keep [.input]
    (expression (swapLeft id)).val ≠ (expression (swapRight id)).val ∧
    ∃ post, Nested.ReturnsAt cfg st cx (expression (swapLeft id)) post (Flow.flag true) ∧
      Nested.ReturnsAt cfg st cx (expression (swapRight id)) post (Flow.flag true) := by
  have ok : Valid (.call keep [.input]) := ⟨keep_name,by decide,trivial,trivial⟩
  obtain ⟨a,b,first,second,_,same⟩ := private_iff cfg entry ok
  have eq : a = b := same.mpr rfl
  subst b
  exact ⟨distinct_syntax cfg ok,a,first,second⟩

theorem separate_stores (cfg : Input) (entry : Nested.Entry st cx n .undef) :
    let set := Tree.call produce []
    compare (raw (swapLeft set)) (raw (swapRight set)) = some .equivalent ∧
    ∃ a b, Nested.ReturnsAt cfg st cx (expression (swapLeft set)) a (Flow.flag true) ∧
      Nested.ReturnsAt cfg st cx (expression (swapRight set)) b (Flow.flag true) ∧ a ≠ b := by
  have ok : Valid (.call produce []) := ⟨produce_name,by decide,trivial⟩
  obtain ⟨a,b,first,second,_,same⟩ := private_iff cfg entry ok
  exact ⟨public_match ok,a,b,first,second,fun eq => by cases same.mp eq⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.produce_name
#print axioms JsProof.JSCert.Source.CallTree.keep_name
#print axioms JsProof.JSCert.Source.CallTree.valid_swaps
#print axioms JsProof.JSCert.Source.CallTree.distinct_syntax
#print axioms JsProof.JSCert.Source.CallTree.public_match
#print axioms JsProof.JSCert.Source.CallTree.private_iff
#print axioms JsProof.JSCert.Source.CallTree.same_store
#print axioms JsProof.JSCert.Source.CallTree.separate_stores
