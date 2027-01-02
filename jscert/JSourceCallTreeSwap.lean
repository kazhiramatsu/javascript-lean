import JSourceCallTreeTrace

/-!
Swapping a receiver read with a call leaves the evaluation of that
call in the same state. The target observes the permuted list of
actuals. Equal inputs share one activation and the entire final store.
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

theorem shared (entry : Nested.Entry st cx n x) (b : Pipe.Build st p n)
    (l : Arguments cfg b.result cx (n+2) args x mid)
    (r : Arguments cfg b.result cx (n+2) more x mid)
    (name : Invariant.Name (Binding.origin p.text).val)
    (small : args.length ≤ 10^10) (eq : values x args = values x more) :
    ∃ post, Evaluated cfg st cx n (.call p args) x post ∧
      Evaluated cfg st cx n (.call p more) x post := by
  obtain ⟨post,first⟩ := launch entry b l small
  have second : Invoke.Session cfg cx b (operands more) mid (values x more) post :=
    ⟨first.context,first.capture,r.ordered,eq ▸ first.called⟩
  exact ⟨post,finish entry b l name first,finish entry b r name second⟩

theorem exchange (cfg : Input) (entry : Nested.Entry st cx n x)
    (ok : Valid (.call p (.input :: q :: args))) (eq : value x q = x) :
    ∃ post, Evaluated cfg st cx n (.call p (.input :: q :: args)) x post ∧
      Evaluated cfg st cx n (.call p (q :: .input :: args)) x post := by
  obtain ⟨name,small,_,good,rest⟩ := ok
  obtain ⟨b⟩ := Pipe.create entry.basis entry.counter p
  have inside := entry.inside b
  obtain ⟨mid,child⟩ := evaluate cfg inside good
  obtain ⟨_,tail⟩ := evaluateArgs cfg child.resume rest
  have l := prepend (receiver cfg inside) (prepend child tail)
  have r := prepend child (prepend (receiver cfg child.resume) tail)
  exact shared entry b l r name small (by simp only [values,value,eq])

theorem Evaluated.unique (a : Evaluated cfg st cx n q x after)
    (b : Evaluated cfg st cx n q x other) : after = other :=
  ((b.iff _ _).mp a.ran).1

theorem Evaluated.exchanged (a : Evaluated cfg st cx n (.call p (.input :: q :: args)) x after)
    (b : Evaluated cfg st cx n (.call p (q :: .input :: args)) x other)
    (ok : Valid (.call p (.input :: q :: args))) :
    after = other ↔ value x q = x := by
  constructor
  · intro same
    subst other
    have first := a.argument (j := 0) (q := .input) rfl
    have next := b.argument (j := 0) (q := q) rfl
    have index : endArgs (n+2) (.input :: q :: args) =
        endArgs (n+2) (q :: .input :: args) := by
      simp [endArgs,declarations,terms]
    rw [index] at first
    have agree := Option.some.inj (next.symm.trans first)
    unfold Objects.Descriptor.fresh at agree
    exact (Objects.Descriptor.data.inj agree).1
  · intro eq
    obtain ⟨_,left,right⟩ := exchange cfg a.input ok eq
    exact (a.unique left).trans (right.unique b)

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.shared
#print axioms JsProof.JSCert.Source.CallTree.exchange
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.unique
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.exchanged
