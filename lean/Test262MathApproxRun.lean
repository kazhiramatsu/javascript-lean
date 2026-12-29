import Test262MathApproxChoice

/-!
A diagnosis is stronger than one successful evaluation. The reference implementation must meet every assertion, the adjacent policy must encounter an actual first mismatch, and for every policy the run must succeed exactly when it agrees at all the requested arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathApprox
open JsProof.Values
open Binary64 (infinity)

abbrev Program := List Assertion

def Assertion.requested (a : Assertion) :=
  match a.op.route with
  | .request _ => true
  | .fixed _ => false

def Assertion.Passes (a : Assertion) (f : Policy) :=
  (a.op.answer f).sameValue a.expected = true

def Assertion.Agrees (a : Assertion) (f : Policy) :=
  ∀ q, a.op.route = .request q → f q = reference q

theorem Assertion.ideal {a : Assertion} (h : a.Rationale) (req : a.op.route = .request q) :
    Ideal q a.expected ∧ reference q = a.expected ∧ Adjacent a.expected (nearby q) := by
  rw [Rationale,req] at h
  obtain ⟨got,bound⟩ := h
  have eq : reference q = a.expected := by rw [reference,got];rfl
  exact ⟨candidate_ideal got,eq,by rw [nearby,eq];exact adjacent bound⟩

theorem Assertion.agreement {a : Assertion} (h : a.Rationale) (f : Policy) : a.Passes f ↔ a.Agrees f := by
  rw [Passes,Number.sameValue_iff,Invocation.answer,Agrees]
  cases path : a.op.route with
  | fixed y =>
    rw [Rationale,path] at h
    exact ⟨fun _ _ impossible => (by cases impossible),fun _ => h⟩
  | request q =>
    have eq := (Assertion.ideal h path).2.1
    exact ⟨fun success r hit => by cases hit;exact success.trans eq.symm,
      fun yes => (yes q rfl).trans eq⟩

inductive Executes (f : Policy) : Program → Prop
  | nil : Executes f []
  | next : Assertion.Passes a f → Executes f tail → Executes f (a::tail)

inductive Fails (f : Policy) : Program → Prop
  | stop {a : Assertion} : a.op.route = .request q → Ideal q a.expected → Adjacent a.expected (f q) →
      ¬Assertion.Passes a f → Fails f (a::tail)
  | next : Assertion.Passes a f → Fails f tail → Fails f (a::tail)

theorem Fails.not_executed (bad : Fails f p) : ¬ Executes f p := by
  induction bad with
  | stop _ _ _ mismatch =>
    intro ok;cases ok with | next head _ => exact mismatch head
  | next _ _ ih =>
    intro ok;cases ok with | next _ rest => exact ih rest

def Agrees (p : Program) (f : Policy) := ∀ a ∈ p, Assertion.Agrees a f

theorem executed_iff (valid : ∀ a ∈ p, Assertion.Rationale a) (f : Policy) :
    Executes f p ↔ Agrees p f := by
  induction p with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => .nil⟩
  | cons a tail ih =>
    have one := Assertion.agreement (valid _ (.head _)) f
    have rest := ih (fun _ mem => valid _ (.tail _ mem))
    constructor
    · intro ok x seen
      cases ok with
      | next head more =>
        cases seen with
        | head => exact one.mp head
        | tail _ h => exact rest.mp more _ h
    · exact fun yes => .next (one.mpr (yes _ (.head _))) (rest.mpr (fun _ h => yes _ (.tail _ h)))

theorem breaks (valid : ∀ a ∈ p, Assertion.Rationale a)
    (someBranch : p.any Assertion.requested = true) : Fails nearby p := by
  induction p with
  | nil => cases someBranch
  | cons a tail ih =>
    have good := valid _ (.head _)
    cases path : a.op.route with
    | fixed y =>
      rw [List.any_cons,Assertion.requested,path] at someBranch
      have same := (Assertion.agreement good nearby).mpr (fun _ req => by rw [path] at req;cases req)
      exact .next same (ih (fun _ h => valid _ (.tail _ h)) someBranch)
    | request q =>
      obtain ⟨ideal,_,adj⟩ := Assertion.ideal good path
      refine .stop path ideal adj ?_
      intro ok
      rw [Assertion.Passes,Number.sameValue_iff,Invocation.answer,path] at ok
      exact adj.different ok.symm

def approved (p : Program) := p.all Assertion.check && p.any Assertion.requested

structure Runs (p : Program) : Prop where
  justified : ∀ a ∈ p, Assertion.Rationale a
  relevant : p.any Assertion.requested = true
  ideal : Executes reference p
  exactBoundary : ∀ f, Executes f p ↔ Agrees p f
  adjacentFailure : Fails nearby p

theorem all_iff {p : Program} : p.all Assertion.check = true ↔ ∀ a ∈ p, Assertion.Rationale a := by
  induction p with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true,Assertion.check_iff,ih]
    constructor
    · rintro ⟨first,more⟩ x seen
      cases seen with
      | head => exact first
      | tail _ h => exact more _ h
    · exact fun h => ⟨h _ (.head _),fun _ hx => h _ (.tail _ hx)⟩

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,all_iff]
  exact ⟨fun ⟨h,req⟩ => ⟨h,req,(executed_iff h reference).mpr (fun _ _ _ _ => rfl),
    executed_iff h,breaks h req⟩,fun ok => ⟨ok.justified,ok.relevant⟩⟩

end JsProof.Test262.MathApprox
