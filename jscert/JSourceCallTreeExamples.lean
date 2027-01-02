import JSourceCallTreeBoundary

/-!
The second argument is a call that runs the reset loop when the
receiver is truthy. Although it contributes no value to the return,
its activation, its argument, and its result remain in the final heap.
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

open Pipe (keep produce reset)

def exampleTree : Code := .call keep [.call produce [],.call reset [.input]]
def exampleText : Text := .call keep.text [.call produce.text [],.call reset.text [.input]]

theorem example_parsed : parse exampleText = some exampleTree := by kernel_rfl

theorem example_compiled : compile exampleText = some (
    Invoke.immediate keep.cmds (Binding.origin keep.text)
      [Invoke.immediate produce.cmds (Binding.origin produce.text) [],
        Invoke.immediate reset.cmds (Binding.origin reset.text) [F.expr_this_0]]) :=
  compiled example_parsed

theorem example_order (n : Nat) (x : Flow.Val) :
    sites n x exampleTree =
      [⟨n+2,n+4,produce,[]⟩,⟨n+7,n+9,reset,[x]⟩,
        ⟨n,n+12,keep,[Flow.flag true,reset.output x]⟩] := by
  rfl

theorem wired (cfg : Input) (entry : Nested.Entry st cx n x) :
    ∃ post, Nested.ReturnsAt cfg st cx (expression exampleTree) post (Flow.flag true) ∧
      Record post.val ⟨n+2,n+4,produce,[]⟩ ∧
      Record post.val ⟨n+7,n+9,reset,[x]⟩ ∧
      Record post.val ⟨n,n+12,keep,[Flow.flag true,reset.output x]⟩ ∧
      Property.readOwn post.val (ArgObject.addr (n+13)) (.string (ByteIndex.digits 1)) =
        some (.fresh (reset.output x)) ∧
      Allocation post.val (n+15) := by
  obtain ⟨post,h⟩ := evaluate cfg entry (parse_iff.mp example_parsed).2
  have record := h.records
  rw [example_order] at record
  exact ⟨post,h.returns,record _ (.head _),record _ (.tail _ (.head _)),h.outer,
    h.argument (j := 1) (q := .call reset [.input]) rfl,h.counter⟩

theorem same_output : compare exampleText (.call keep.text [.call produce.text []]) =
    some .equivalent := by kernel_rfl

theorem extra_execution (cfg : Input) (entry : Nested.Entry st cx n x) :
    ∃ a b, Nested.ReturnsAt cfg st cx (expression exampleTree) a (Flow.flag true) ∧
      Nested.ReturnsAt cfg st cx (expression (.call keep [.call produce []])) b (Flow.flag true) ∧
      Pipeline.Visible st.val a.val b.val ∧ a ≠ b := by
  obtain ⟨a,left⟩ := evaluate cfg entry (parse_iff.mp example_parsed).2
  have ok : Valid (.call keep [.call produce []]) :=
    ⟨keep_name,by decide,⟨produce_name,by decide,trivial⟩,trivial⟩
  obtain ⟨b,right⟩ := evaluate cfg entry ok
  exact ⟨a,b,left.returns,right.returns,Pipeline.visible left.prior right.prior,
    (left.extra right (by intro absent; cases absent)).2⟩

theorem omitted : compare (.call keep.text []) .input = some (.different (Flow.flag true)) := by
  kernel_rfl

theorem invalid_suffix :
    compare (.call keep.text [.input,.call "export function run(x) { while (x) {} return x; }" []])
      .input = none := by
  kernel_rfl

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.example_parsed
#print axioms JsProof.JSCert.Source.CallTree.example_compiled
#print axioms JsProof.JSCert.Source.CallTree.example_order
#print axioms JsProof.JSCert.Source.CallTree.wired
#print axioms JsProof.JSCert.Source.CallTree.same_output
#print axioms JsProof.JSCert.Source.CallTree.extra_execution
#print axioms JsProof.JSCert.Source.CallTree.omitted
#print axioms JsProof.JSCert.Source.CallTree.invalid_suffix
