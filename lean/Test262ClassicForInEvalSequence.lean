import Test262ClassicForInEvalMembership

/-!
Multiple for loops in separate try statements. Every accepted initializer completes normally and no catch body is reached. Unsupported membership checks produce no execution certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForInEval
open JsProof.Objects (Heap)
open ClassicFor (Execution Final Loop skip)
open ForOf (Exit Scalar)

def eval (h : Heap Unit) (strict : Bool) (v : Scalar) (q : Query) : Option Outcome := do
  let n ← index v q
  guard (contains h n)
  pure (after strict v q)

def Evaluation (h : Heap Unit) (strict : Bool) (v : Scalar) (q : Query) (r : Outcome) : Prop :=
  ∃ n, index v q = some n ∧ Present h n ∧ r = after strict v q

theorem eval_iff {h strict v q r} : eval h strict v q = some r ↔ Evaluation h strict v q r := by
  constructor
  · intro ok
    obtain ⟨n,key,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,hit,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ⟨n,key,contains_iff.mp (ScopeEval.allowed hit),rfl⟩
  · rintro ⟨n,key,member,rfl⟩
    rw [eval,key]
    change ((guard (contains h n) : Option Unit) >>= fun _ => some (after strict v q)) = _
    rw [contains_iff.mpr member]
    rfl

/-- Execute a loop with an already resolved initializer. Its value
is discarded, while its store reaches both the test and the body. -/
def loop (out : Outcome) : Loop Scalar :=
  ⟨fun _ => (.ok (),out.caller),skip,fun s => (.ok (number 1),s),
    fun s => (.stop none none,s),skip⟩

def stop (v : Scalar) : Final Scalar := ⟨.body,.stop none (some .undef),v⟩

theorem breaks (out : Outcome) (old : Scalar) :
    Execution (loop out) [] 1 old (stop out.caller) ∧
    (stop out.caller).statement = (.normal (some .undef),out.caller) := by
  exact ⟨ClassicFor.early (e := .stop none none)
    (.ready rfl rfl) rfl rfl rfl rfl,rfl⟩

structure Crossed (h : Heap Unit) (strict : Bool) (v : Scalar) (q : Query)
    (r : Outcome) : Prop where
  inner : Evaluation h strict v q r
  ran : Execution (loop r) [] 1 v (stop r.caller)
  success : (stop r.caller).statement = (.normal (some .undef),r.caller)

inductive Sequence (h : Heap Unit) (strict : Bool) : Scalar → List Query → Scalar → Prop
  | nil : Sequence h strict v [] v
  | cons : Crossed h strict v q r → Sequence h strict r.caller qs u →
      Sequence h strict v (q :: qs) u

def visit (h : Heap Unit) (strict : Bool) (v : Scalar) : List Query → Option Scalar
  | [] => some v
  | q :: qs => do
    let r ← eval h strict v q
    visit h strict r.caller qs

theorem visit_iff {h strict v qs u} :
    visit h strict v qs = some u ↔ Sequence h strict v qs u := by
  induction qs generalizing v with
  | nil => exact ⟨fun x => by cases x;exact .nil,fun x => by cases x;rfl⟩
  | cons q qs ih =>
    constructor
    · intro x
      rw [visit] at x
      obtain ⟨r,ok,x⟩ := GeneratorMeta.unpack x
      exact .cons ⟨eval_iff.mp ok,(breaks r v).1,(breaks r v).2⟩ (ih.mp x)
    · intro x
      cases x with
      | cons a b =>
        rw [visit,eval_iff.mpr a.inner]
        exact ih.mpr b

theorem Sequence.strict {h v qs u} (ok : Sequence h true v qs u) : v = u := by
  induction ok with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_,_,_,result⟩ := head.inner
    rw [← ih,result]
    cases ‹Query› <;> rfl

theorem Sequence.independent {h strict v qs u} (ok : Sequence h strict v qs u)
    {other : Heap Unit} (same : other.node 0 = h.node 0) :
    Sequence other strict v qs u := by
  induction ok with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨n,key,member,r⟩ := head.inner
    exact .cons ⟨⟨n,key,member.independent same,r⟩,head.ran,head.success⟩ ih

end JsProof.Test262.ClassicForInEval
