import Test262IteratorRealmErrorCall

/-! Both error assertions refer to the same array iterator. The
assertion reads the actual constructor after IteratorClose and
compares it to an independently resolved constructor reference. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRealmError
open Objects
open GeneratorMeta (key guarded)
open IteratorRealms
open IteratorPlan (Method staticRead static_get)
open IteratorTrace (Cell Memory data)

structure Claim where
  method : Method
  expected : Side
  deriving Repr, Lean.ToExpr

structure Program where
  different : Bool
  localCall : Claim
  boundCall : Claim
  deriving Repr, Lean.ToExpr

def inspect (h : Memory) (i : ObjectId) (r : Side) (c : Claim) : Option Memory := do
  guard (globalRead h c.expected "TypeError" c.expected.error)
  guard (method h i c.method r)
  let (.throwValue (.object err),t) ← call h i c.method r | none
  guard (!(data t).invalid)
  let .object actual ← staticRead t err (key "constructor") | none
  guard (decide (actual = (owner (r.method c.method)).error))
  guard (decide (actual = c.expected.error))
  return t

def Observed (h : Memory) (i : ObjectId) (r : Side) (c : Claim) (t : Memory) :=
  GlobalRead h c.expected "TypeError" c.expected.error ∧
    MethodRead h i c.method r ∧ (data t).invalid = false ∧
    c.expected = r ∧ ∃ err, Invalid h (r.method c.method) i c.method (.throwValue (.object err),t) ∧
      ∀ op : Calls Cell, Get op t err (key "constructor") (.object err) t.nodes.length
        (.normal (.object c.expected.error),t)

theorem observed {h i r c t} (ok : inspect h i r c = some t) :
    Observed h i r c t := by
  obtain ⟨_,checked,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,resolved,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨answer,called,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨value,read,rest⟩ := Assign.bind_some_iff.mp rest
    cases value with
    | object id =>
      obtain ⟨_,created,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,wanted,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      obtain ⟨origin,invalid⟩ := active called
      have address := of_decide_eq_true (guarded created)
      rw [origin] at address
      have same := of_decide_eq_true (guarded wanted)
      rw [same] at read
      exact ⟨global_read (guarded checked),read_method (guarded resolved),
        IteratorTrace.false_of_guard valid,(IteratorRealms.distinct _ _).mp (same.symm.trans address),
        _,invalid,static_get read⟩
    | _ => cases rest
  · cases rest

def compare (p : Program) : Option Memory := do
  guard (globalRead initial .main "TypeError" Side.main.error)
  guard (globalRead initial .guest "TypeError" Side.guest.error)
  guard (decide (decide (Side.main.error ≠ Side.guest.error) = p.different))
  let (i,h) ← values initial []
  let t ← inspect h i .main p.localCall
  inspect t i .guest p.boundCall

def check (p : Program) := (compare p).isSome

def Verified (p : Program) :=
  GlobalRead initial .main "TypeError" Side.main.error ∧
    GlobalRead initial .guest "TypeError" Side.guest.error ∧
    (Side.main.error ≠ Side.guest.error ↔ p.different = true) ∧
    ∃ i h t u, Source initial [] i h ∧ Observed h i .main p.localCall t ∧
      Observed t i .guest p.boundCall u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : compare p with
  | none => rw [result] at ok; cases ok
  | some u =>
    unfold compare at result
    obtain ⟨_,localRead,rest⟩ := Assign.bind_some_iff.mp result
    obtain ⟨_,guestRead,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,different,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨i,h⟩,constructed,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨t,localCall,guestCall⟩ := Assign.bind_some_iff.mp rest
    refine ⟨global_read (guarded localRead),global_read (guarded guestRead),?_,i,h,t,u,
      source constructed,observed localCall,observed guestCall⟩
    rw [← of_decide_eq_true (guarded different),decide_eq_true_eq]

end JsProof.Test262.IteratorRealmError
