import Test262StringArrayIndexCall

set_option backward.match.sparseCases false
namespace JsProof.Test262.StringArrayIndex
open Values (Text)
open SearchScripts (Realm)

structure Program where
  name : String
  items : List Text
  tests : List Test
  deriving Lean.ToExpr

def run (id : String) (h : Realm) : List Test → Option Realm
  | [] => some h
  | q :: qs => (step id h q).bind (fun u => run id u qs)

inductive Steps (id : String) : Realm → List Test → Realm → Prop where
  | done : Steps id h [] h
  | more : Step id h q t → Steps id t qs u → Steps id h (q::qs) u

theorem steps {id : String} (ok : run id h qs = some u) : Steps id h qs u := by
  induction qs generalizing h with
  | nil => cases ok; exact .done
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨_,one,later⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .more (stepped one) (ih later)

def check (p : Program) :=
  ((create p.name p.items).bind (fun t => run p.name t p.tests)).isSome

def Verified (p : Program) :=
  ∃ t u, Created p.name p.items t ∧ Steps p.name t p.tests u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases initial : create p.name p.items with
  | none => rw [initial] at ok; cases ok
  | some t =>
    rw [initial,Option.bind_some] at ok
    cases rest : run p.name t p.tests with
    | none => rw [rest] at ok; cases ok
    | some u => exact ⟨t,u,created initial,steps rest⟩

end JsProof.Test262.StringArrayIndex
