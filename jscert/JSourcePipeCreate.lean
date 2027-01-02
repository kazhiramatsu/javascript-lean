import JSourcePipeHeap

/-!
Run spec_creating_function_object for each strict closure, starting
every creation in the final heap of the preceding creation. Only the
rules' actual completion records supply the addresses and stores.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}
variable {cfg : Input} {st mid post : St} {caller : Ctx} {recv : E .t_value}
  {fn : Ref} {fns : List Ref} {s t u : T} {out : E .t_out}

def make (p : Package) :=
  Creation.create Binding.root p.cmds (Binding.origin p.text)

inductive Creates (cfg : Input) (caller : Ctx) : St → List Package → List Ref → St → Prop where
  | nil (st : St) : Creates cfg caller st [] [] st
  | cons {st mid post : St} {p : Package} {ps : List Package}
      {fn : Ref} {fns : List Ref} {out : E .t_out}
      (run : Execution.Derives cfg (.expr st caller (make p) out))
      (receipt : out.val = normalOut mid.val fn.val)
      (tail : Creates cfg caller mid ps fns post) :
      Creates cfg caller st (p :: ps) (fn :: fns) post

abbrev Build (st : St) (p : Package) (n : Nat) :=
  Creation.Build st Binding.root p.cmds (Binding.origin p.text) n

theorem create (valid : Basis st.val) (counter : Allocation st.val n) (p : Package) :
    Nonempty (Build st p n) := by
  obtain ⟨_,placed⟩ := Binding.place (source := Binding.origin p.text)
    valid.state counter valid.root rfl p.cmds
  obtain ⟨builder,_⟩ := Creation.build placed valid.thrower
  exact ⟨builder⟩

theorem read_ref {x : T} (eq : Concrete.asVal x = ArgObject.addr n) : x = ArgObject.addr n := by
  cases x <;> first | exact eq | cases eq

theorem Creates.cons_iff (b : Build st p n) :
    Creates cfg caller st (p :: ps) fns post ↔
      ∃ rest, fns = WithStmt.pointer n :: rest ∧ Creates cfg caller b.result ps rest post := by
  constructor
  · intro creation
    cases creation with
    | @cons _ mid _ _ _ fn refs out run receipt tail =>
      have matched := receipt.symm.trans ((congrArg Subtype.val (b.iff.mp run)).trans b.answer_eq)
      have state : mid = b.result := Subtype.ext (congrArg (fun t => t.atN 0) matched)
      have ref : fn = WithStmt.pointer n := Subtype.ext
        (read_ref (congrArg (fun t => (t.atN 1).atN 1) matched))
      subst mid fn
      exact ⟨refs,rfl,tail⟩
  · rintro ⟨refs,rfl,tail⟩
    exact .cons b.run b.answer_eq tail

theorem Creates.append {more : List Ref}
    (a : Creates cfg caller st ps fns mid) (b : Creates cfg caller mid qs more post) :
    Creates cfg caller st (ps ++ qs) (fns ++ more) post := by
  induction a with
  | nil => exact b
  | cons run receipt _ ih => exact .cons run receipt (ih b)

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.create
#print axioms JsProof.JSCert.Source.Pipe.read_ref
#print axioms JsProof.JSCert.Source.Pipe.Creates.cons_iff
#print axioms JsProof.JSCert.Source.Pipe.Creates.append
