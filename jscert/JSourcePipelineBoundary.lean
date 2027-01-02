import JSourcePipelineSame

/-!
A caller may use any observation determined by the result and the
pre-existing heap. Internal allocations distinguish different stage
counts, even for extensionally equal pipelines.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def Responds (cfg : Input) (caller : Ctx) (recv : E .t_value) (st : St)
    (texts : List String) (x : Flow.Val) (test : St → Flow.Val → Prop) :=
  ∃ t z, Executes cfg caller recv st texts x t z ∧ test t z

def Stable (st : St) (test : St → Flow.Val → Prop) :=
  ∀ (a b : St) y, Visible st.val a.val b.val → (test a y ↔ test b y)

theorem Same.observe (h : Same cfg left right) (active : Pipe.Active st recv x)
    (c d : Ctx) {test : St → Flow.Val → Prop} (agree : Stable st test) :
    Responds cfg c recv st left x test ↔ Responds cfg d recv st right x test := by
  obtain ⟨a,b,y,view,actual⟩ := h _ _ _ active
  constructor
  · rintro ⟨t,z,first,observed⟩
    obtain ⟨rfl,rfl⟩ := (actual _ _ _).1.mp first
    exact ⟨_,_,(actual d _ _).2.mpr ⟨rfl,rfl⟩,(agree _ _ _ view).mp observed⟩
  · rintro ⟨t,z,second,observed⟩
    obtain ⟨rfl,rfl⟩ := (actual _ _ _).2.mp second
    exact ⟨_,_,(actual c _ _).1.mpr ⟨rfl,rfl⟩,(agree _ _ _ view).mpr observed⟩

theorem observed_iff (cfg : Input)
    (l : Pipe.parse left = some ps) (r : Pipe.parse right = some qs) :
    Same cfg left right ↔
      ∀ st recv x, Pipe.Active st recv x → ∀ c d test, Stable st test →
        (Responds cfg c recv st left x test ↔ Responds cfg d recv st right x test) := by
  constructor
  · exact fun h _ _ _ active c d _ valid => h.observe active c d valid
  · intro responses
    apply (same_iff cfg l r).mpr
    apply Decidable.byContradiction
    intro diff
    have active := initial (probe_cases ps qs)
    obtain ⟨a,first⟩ := finish cfg l active
    obtain ⟨b,second⟩ := finish cfg r active
    have matchTest := responses _ _ _ active Binding.caller Binding.caller
      (fun _ z => z = Pipe.apply ps (probe ps qs)) (fun _ _ _ _ => Iff.rfl)
    obtain ⟨t,z,actual,eq⟩ := matchTest.mp ⟨_,_,first.ran _,rfl⟩
    exact separates diff (eq.symm.trans ((second.exact _ _ _).mp actual).2)

theorem counter_iff {x' : Flow.Val} {recv' : E .t_value}
    (a : Finished cfg st left recv x after y) (b : Finished cfg st right recv' x' other z)
    (allocation : Allocation st.val n) :
    after.val.atN 2 = other.val.atN 2 ↔ left.length = right.length := by
  rw [(a.counter _ allocation).counter,(b.counter _ allocation).counter,index_inj]
  omega

theorem distinct_states {caller' : Ctx} (active : Pipe.Active st recv x)
    (l : Executes cfg caller recv st left x after y)
    (r : Executes cfg caller' recv st right x other z)
    (diff : left.length ≠ right.length) :
    after.val.atN 2 ≠ other.val.atN 2 ∧ after ≠ other := by
  have ⟨_,first,_⟩ := l
  have ⟨_,second,_⟩ := r
  obtain ⟨_,allocation⟩ := active.basis.state.allocation
  have boundary := counter_iff (l.outcome first active).2 (r.outcome second active).2 allocation
  exact ⟨fun eq => diff (boundary.mp eq),fun eq => diff (boundary.mp (congrArg (fun s : St => s.val.atN 2) eq))⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.Same.observe
#print axioms JsProof.JSCert.Source.Pipeline.observed_iff
#print axioms JsProof.JSCert.Source.Pipeline.counter_iff
#print axioms JsProof.JSCert.Source.Pipeline.distinct_states
