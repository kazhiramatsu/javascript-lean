import JSourceCallTreeBridge

/-!
Equivalence is defined on the actual compiled expression trees.
The decision cannot succeed by discarding invalid operands or by
comparing two programs with no derivation.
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

variable {f : E .t_expr}

def decidePair (q r : Code) : Pipeline.Verdict :=
  if form q = form r then .equivalent else .different (test (form q) (form r))

def compare (left right : Text) : Option Pipeline.Verdict := do
  let q ← parse left
  let r ← parse right
  return decidePair q r

def Same (cfg : Input) (left right : Text) :=
  ∃ e f, compile left = some e ∧ compile right = some f ∧ Nested.Equivalent cfg e f

theorem rejected (left right : Text) :
    compare left right = none ↔ Rejected left ∨ Rejected right := by
  rw [← none_iff,← none_iff,compare]
  cases parse left <;> cases parse right <;> simp

theorem pair {v : Pipeline.Verdict} (h : compare left right = some v) :
    ∃ q r, parse left = some q ∧ parse right = some r ∧ decidePair q r = v := by
  unfold compare at h
  cases l : parse left <;> cases r : parse right <;> rw [l,r] at h <;>
    first | cases h; exact ⟨_,_,rfl,rfl,rfl⟩ | contradiction

theorem checked (l : parse left = some q) (r' : parse right = some r) :
    compare left right = some .equivalent ↔ form q = form r := by
  rw [compare,l,r']
  change some (decidePair q r) = some _ ↔ _
  rw [Option.some.injEq,decidePair]
  split <;> simp_all

theorem equivalent_iff (cfg : Input) (ok : Valid q) (valid : Valid r) :
    Nested.Equivalent cfg (expression q) (expression r) ↔ form q = form r := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro ne
    obtain ⟨n,alloc⟩ := Pipe.basis.state.allocation
    have entry := Nested.enter Pipe.basis alloc (Pipeline.initial (test_cases (form q) (form r))).value
    obtain ⟨_,a⟩ := evaluate cfg entry ok
    obtain ⟨_,b⟩ := evaluate cfg entry valid
    obtain ⟨first,run,answer⟩ := a.ran
    obtain ⟨second,ran,output⟩ := b.ran
    obtain ⟨_,_,_,_,l,r⟩ := h.identical entry run ran
    exact different ne ((DefaultCall.answer_inj.mp (answer.symm.trans l)).2.trans
      (DefaultCall.answer_inj.mp (r.symm.trans output)).2)
  · intro eq st cx n x entry
    obtain ⟨_,a⟩ := evaluate cfg entry ok
    obtain ⟨_,b⟩ := evaluate cfg entry valid
    refine ⟨_,_,_,Pipeline.visible a.prior b.prior,a.returns,?_⟩
    rw [(form_iff _ _).mp eq x]
    exact b.returns

theorem compiled_iff (cfg : Input) (l : compile left = some e) (r : compile right = some f) :
    compare left right = some .equivalent ↔ Nested.Equivalent cfg e f := by
  obtain ⟨q,a,rfl⟩ := compile_iff.mp l
  obtain ⟨r,b,rfl⟩ := compile_iff.mp r
  exact (checked a b).trans (equivalent_iff cfg (parse_iff.mp a).2 (parse_iff.mp b).2).symm

theorem same_iff (cfg : Input) (left right : Text) :
    compare left right = some .equivalent ↔ Same cfg left right := by
  constructor
  · intro h
    obtain ⟨q,r,a,b,_⟩ := pair h
    exact ⟨_,_,compiled a,compiled b,(compiled_iff cfg (compiled a) (compiled b)).mp h⟩
  · rintro ⟨_,_,a,b,same⟩
    exact (compiled_iff _ a b).mpr same

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.rejected
#print axioms JsProof.JSCert.Source.CallTree.pair
#print axioms JsProof.JSCert.Source.CallTree.checked
#print axioms JsProof.JSCert.Source.CallTree.equivalent_iff
#print axioms JsProof.JSCert.Source.CallTree.compiled_iff
#print axioms JsProof.JSCert.Source.CallTree.same_iff
