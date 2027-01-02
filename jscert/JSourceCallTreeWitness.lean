import JSourceCallTreeCompare

/-! A separating argument gives two actual runs on the initial heap
as well as guaranteed distinct results on all admissible entries. -/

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

def SameFlow (q r : Code) :=
  ∀ checked x s t out, Flow.Runs (Pipeline.machine (terms q) checked) (program q x) s out t ↔
    Flow.Runs (Pipeline.machine (terms r) checked) (program r x) s out t

theorem same_flow (l : parse left = some q) (b : parse right = some r) :
    compare left right = some .equivalent ↔ SameFlow q r := by
  rw [checked l b,form_iff]
  constructor
  · intro eq checked x s t out
    rw [runs_iff,runs_iff,eq]
  · intro h x
    let s := Flow.Module.initial (moduleFor q)
    have ran := (h true x s s _).mp (execute q x s true)
    exact Except.ok.inj ((runs_iff r x true s s _).mp ran).1

def Produces (cfg : Input) (text : Text) (x y : Flow.Val) :=
  ∃ q, parse text = some q ∧
    (∀ st cx n, Nested.Entry st cx n x → ∃ post,
      Nested.ReturnsAt cfg st cx (expression q) post y ∧ Evaluated cfg st cx n q x post) ∧
    ∀ checked s t out, Flow.Runs (Pipeline.machine (terms q) checked) (program q x) s out t ↔
      out = .ok y ∧ t = s

theorem produces (cfg : Input) (p : parse text = some q) (x : Flow.Val) :
    Produces cfg text x (value x q) :=
  ⟨_,p,fun _ _ _ entry => actual cfg entry p (compiled p),fun checked s t out =>
    runs_iff q x checked s t out⟩

theorem Produces.run (h : Produces cfg text x y) (entry : Nested.Entry st cx n x) :
    ∃ e post, compile text = some e ∧ Runs cfg st cx e post y := by
  obtain ⟨q,parsed,real,_⟩ := h
  obtain ⟨post,⟨⟨out,run⟩,exact⟩,_⟩ := real _ _ _ entry
  exact ⟨_,_,compiled parsed,out,run,(exact _).mp run⟩

def Difference (cfg : Input) (left right : Text) (x : Flow.Val) :=
  (x = .undef ∨ x = Flow.flag true) ∧
    ∃ y z, y ≠ z ∧ Produces cfg left x y ∧ Produces cfg right x z

theorem counterexample (cfg : Input) (h : compare left right = some (.different x)) :
    Difference cfg left right x := by
  obtain ⟨q,r,l,b,decision⟩ := pair h
  unfold decidePair at decision
  split at decision
  · contradiction
  · next ne =>
    cases decision
    exact ⟨test_cases _ _,_,_,different ne,produces cfg l _,produces cfg b _⟩

theorem Difference.initial (h : Difference cfg left right x) :
    ∃ n cx e f a b y z, Nested.Entry F.state_initial_0 cx n x ∧
      compile left = some e ∧ compile right = some f ∧ y ≠ z ∧
      Runs cfg F.state_initial_0 cx e a y ∧ Runs cfg F.state_initial_0 cx f b z := by
  obtain ⟨input,y,z,diff,l,r⟩ := h
  obtain ⟨n,alloc⟩ := Pipe.basis.state.allocation
  have entry := Nested.enter Pipe.basis alloc (Pipeline.initial input).value
  obtain ⟨e,a,source,one⟩ := l.run entry
  obtain ⟨f,b,target,two⟩ := r.run entry
  exact ⟨n,_,e,f,a,b,y,z,entry,source,target,diff,one,two⟩

theorem Difference.refutes (h : Difference cfg left right x) : ¬ Same cfg left right := by
  obtain ⟨_,_,_,_,_,_,_,_,entry,l,r,ne,⟨_,first,y⟩,⟨_,second,z⟩⟩ := h.initial
  intro same
  have eq := (compiled_iff cfg l r).mp ((same_iff _ _ _).mpr same)
  obtain ⟨_,_,_,_,a,b⟩ := eq.identical entry first second
  exact ne ((DefaultCall.answer_inj.mp (y.symm.trans a)).2.trans
    (DefaultCall.answer_inj.mp (b.symm.trans z)).2)

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.same_flow
#print axioms JsProof.JSCert.Source.CallTree.produces
#print axioms JsProof.JSCert.Source.CallTree.Produces.run
#print axioms JsProof.JSCert.Source.CallTree.counterexample
#print axioms JsProof.JSCert.Source.CallTree.Difference.initial
#print axioms JsProof.JSCert.Source.CallTree.Difference.refutes
