import JSourceCallReaderFlow
import JSourceCallTreeContext

/-! Comparison of accepted source strings is for the caller-visible
observations of Nested.Equivalent. Fresh private records can differ.
Both programs must parse even when the distinguishing input would
bypass a particular use of the result. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}
variable {cfg : Input} {st post other : St} {cx : Ctx} {n i : Nat}
  {e f : E .t_expr} {x y : Flow.Val} {out : Out}
variable {verdict : Pipeline.Verdict}

def compare (left right : String) : Option Pipeline.Verdict := do
  let a ← read left
  let b ← read right
  pure (CallTree.decidePair a b)

def Same (cfg : Input) (left right : String) :=
  ∃ e f, compile left = some e ∧ compile right = some f ∧ Nested.Equivalent cfg e f

theorem compare_none :
    compare left right = none ↔ read left = none ∨ read right = none := by
  rw [compare]
  cases read left <;> cases read right <;> simp

theorem pair (result : compare left right = some verdict) :
    ∃ q r, read left = some q ∧ read right = some r ∧ CallTree.decidePair q r = verdict := by
  obtain ⟨q,a,more⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨r,b,same⟩ := Option.bind_eq_some_iff.mp more
  exact ⟨q,r,a,b,Option.some.inj same⟩

theorem normalized_compare (a : read left = some q) (b : read right = some r) :
    compare left right = CallTree.compare (modules (surface q)) (modules (surface r)) := by
  rw [compare,CallTree.compare,a,b,(read_iff.mp a).parse,(read_iff.mp b).parse]

theorem checked (a : read left = some q) (b : read right = some r) :
    compare left right = some .equivalent ↔ CallTree.SameFlow q r := by
  rw [normalized_compare a b]
  exact CallTree.same_flow (read_iff.mp a).parse (read_iff.mp b).parse

theorem compiled_iff (cfg : Input) (l : compile left = some e) (r : compile right = some f) :
    compare left right = some .equivalent ↔ Nested.Equivalent cfg e f := by
  obtain ⟨q,a,rfl⟩ := compile_iff.mp l
  obtain ⟨r,b,rfl⟩ := compile_iff.mp r
  rw [normalized_compare (read_iff.mpr a) (read_iff.mpr b)]
  exact CallTree.compiled_iff cfg (CallTree.compiled a.parse) (CallTree.compiled b.parse)

theorem same_iff (cfg : Input) :
    compare left right = some .equivalent ↔ Same cfg left right := by
  constructor
  · intro result
    obtain ⟨q,r,l,b,_⟩ := pair result
    exact ⟨_,_,compiled l,compiled b,(compiled_iff cfg (compiled l) (compiled b)).mp result⟩
  · rintro ⟨_,_,l,r,eq⟩
    exact (compiled_iff _ l r).mpr eq

theorem same_results (eq : compare left right = some .equivalent) (entry : Nested.Entry st cx n x)
    (l : Returns cfg st cx left post y) {z : Flow.Val} (r : Returns cfg st cx right other z) :
    y = z ∧ Pipeline.Visible st.val post.val other.val := by
  obtain ⟨e,f,lc,rc,same⟩ := (same_iff cfg).mp eq
  obtain ⟨one,runL,yEq⟩ := (returns_iff lc).mp l
  obtain ⟨two,runR,zEq⟩ := (returns_iff rc).mp r
  obtain ⟨_,_,_,visible,a,b⟩ := same.identical entry runL runR
  obtain ⟨lState,lValue⟩ := DefaultCall.answer_inj.mp (yEq.symm.trans a)
  obtain ⟨rState,rValue⟩ := DefaultCall.answer_inj.mp (zEq.symm.trans b)
  exact ⟨lValue.trans rValue.symm,by rw [lState,rState]; exact visible⟩

def Separates (cfg : Input) (left right : String) (x : Flow.Val) :=
  (x = .undef ∨ x = Flow.flag true) ∧
  ∃ n cx a b y z, Nested.Entry F.state_initial_0 cx n x ∧ y ≠ z ∧
    Returns cfg F.state_initial_0 cx left a y ∧ Returns cfg F.state_initial_0 cx right b z

theorem counterexample (cfg : Input) (different : compare left right = some (.different x)) :
    Separates cfg left right x := by
  obtain ⟨q,r,l,b,_⟩ := pair different
  rw [normalized_compare l b] at different
  have witness := CallTree.counterexample cfg different
  obtain ⟨n,cx,e,f,a,o,y,z,entry,lc,rc,ne,one,two⟩ := witness.initial
  exact ⟨witness.1,n,cx,a,o,y,z,entry,ne,
    (returns_iff ((read_iff.mp l).compiled.trans lc)).mpr one,
    (returns_iff ((read_iff.mp b).compiled.trans rc)).mpr two⟩

theorem Separates.refutes (h : Separates cfg left right x) : ¬ Same cfg left right := by
  obtain ⟨_,_,_,_,_,_,_,entry,diff,l,r⟩ := h
  exact fun same => diff (same_results ((same_iff cfg).mpr same) entry l r).1

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.compare_none
#print axioms JsProof.JSCert.Source.CallReader.pair
#print axioms JsProof.JSCert.Source.CallReader.normalized_compare
#print axioms JsProof.JSCert.Source.CallReader.checked
#print axioms JsProof.JSCert.Source.CallReader.compiled_iff
#print axioms JsProof.JSCert.Source.CallReader.same_iff
#print axioms JsProof.JSCert.Source.CallReader.same_results
#print axioms JsProof.JSCert.Source.CallReader.counterexample
#print axioms JsProof.JSCert.Source.CallReader.Separates.refutes
