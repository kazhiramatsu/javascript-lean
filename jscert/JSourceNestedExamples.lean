import JSourceNestedContext

/-!
Concrete strict expression trees and a spelling-only change. A source
change is visible in closure metadata even when the call results and
the allocation counters are identical.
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

open Pipe (produce reset keep)

def resetOfProduce :=
  Invoke.immediate [.reset true] (Binding.origin reset.text)
    [Invoke.immediate [.write true] (Binding.origin produce.text) [F.expr_this_0]]

theorem compiled : compile [produce.text,reset.text] = some resetOfProduce :=
  compile_iff.mpr ⟨[produce,reset],by kernel_rfl,rfl⟩

theorem forwarded (cfg : Input) (entry : Entry st cx n x) :
    ∃ (post : St), ReturnsAt cfg st cx resetOfProduce post (Flow.flag false) ∧
      Slot post.val (n+4) x (Flow.flag true) ∧
      Slot post.val (n+7) (Flow.flag true) (Flow.flag false) ∧ Allocation post.val (n+10) := by
  have parsed : parse [produce.text,reset.text] = some [produce,reset] := by kernel_rfl
  obtain ⟨post,h⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  exact ⟨post,(at_iff compiled).mp (h.returns parsed),h.stage (j := 0) (by decide),
    h.stage (j := 1) (by decide),h.counter⟩

theorem rewritten (cfg : Input) :
    Equivalent cfg resetOfProduce
      (Invoke.immediate [.write false] (Binding.origin Param.constantFalse) [F.expr_this_0]) := by
  let p : Package := ⟨Param.constantFalse,[.write false],by kernel_rfl⟩
  have right : compile [Param.constantFalse] = some (term [p]) :=
    compile_iff.mpr ⟨[p],by unfold p; kernel_rfl,rfl⟩
  exact (compiled_iff cfg compiled right).mp (by kernel_rfl)

theorem reversed (cfg : Input) (entry : Entry st cx n x) :
    ∃ (a b : St), ReturnsAt cfg st cx resetOfProduce a (Flow.flag false) ∧
      Pipeline.Executes cfg cx Invoke.receiver st [produce.text,reset.text] x b (Flow.flag false) ∧
      Pipeline.Visible st.val a.val b.val ∧ a.val.atN 2 = b.val.atN 2 ∧ a.val.atN 0 ≠ b.val.atN 0 := by
  have parsed : parse [produce.text,reset.text] = some [produce,reset] := by kernel_rfl
  obtain ⟨a,h⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  have active : Pipe.Active st Invoke.receiver x := ⟨entry.basis,Invoke.undefinedAt _,entry.argument⟩
  obtain ⟨_,b,flat⟩ := Pipe.launch cfg active entry.counter [produce,reset]
  exact ⟨a,b,(at_iff compiled).mp (h.returns parsed),
    ⟨_,(parse_iff.mp parsed).1,(flat.iff _ _ _).mpr ⟨rfl,rfl⟩⟩,
    Pipeline.visible h.prior flat.preserved,h.counter.counter.trans flat.counter.counter.symm,
    different_order h flat (by decide +kernel)⟩

def spaced := "export function run(x) {  return x; }"

theorem extra_space (cfg : Input) (entry : Entry st cx n x) :
    ∃ (a b : St), Returns cfg st cx [keep.text] a x ∧ Returns cfg st cx [spaced] b x ∧
      Pipeline.Visible st.val a.val b.val ∧ a.val.atN 2 = b.val.atN 2 ∧ a.val.atN 0 ≠ b.val.atN 0 := by
  let other : Package := ⟨spaced,[],by kernel_rfl⟩
  have l : parse [keep.text] = some [keep] := by kernel_rfl
  have r : parse [spaced] = some [other] := by unfold other; kernel_rfl
  obtain ⟨a,h⟩ := evaluate cfg entry (parse_iff.mp l).2
  obtain ⟨b,k⟩ := evaluate cfg entry (parse_iff.mp r).2
  have clock := h.counter.counter.trans k.counter.counter.symm
  refine ⟨a,b,h.returns l,k.returns r,Pipeline.visible h.prior k.prior,clock,?_⟩
  intro heap
  have eq := (internal_iff entry (h.returns l).ran (k.returns r).ran).mp ⟨heap,clock⟩
  exact (by decide +kernel : [keep.text] ≠ [spaced]) eq

theorem verdicts :
    compare [keep.text] [spaced] = some .equivalent ∧
    compare [keep.text] [reset.text] = some (.different (Flow.flag true)) ∧
    compare [produce.text,reset.text] [reset.text,produce.text] = some (.different .undef) ∧
    compare [keep.text] ["export function run(x) { for (; x; x = true) { } return x; }"] = none :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.compiled
#print axioms JsProof.JSCert.Source.Nested.forwarded
#print axioms JsProof.JSCert.Source.Nested.rewritten
#print axioms JsProof.JSCert.Source.Nested.reversed
#print axioms JsProof.JSCert.Source.Nested.extra_space
#print axioms JsProof.JSCert.Source.Nested.verdicts
