import Test262FunctionOrigin

/-!
Counter updates apply to the captured global environment. Ordinary
construction executes immediately. Generator creation leaves the counter
unchanged and the first resume consumes the pending body exactly once.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem recent (r n xs) : counter r ((r,n)::xs) = some n := by
  rw [counter,ite_eq_left rfl]

theorem isolated {r s} (different : s ≠ r) (n xs) :
    counter s ((r,n)::xs) = counter s xs := by rw [counter,ite_eq_right different]

theorem increment_iff {r before after} :
    Body.run r before .increment = some after ↔
      ∃ n, counter r before = some n ∧ n < 9007199254740991 ∧ after = (r,n+1)::before := by
  rw [Body.run]
  constructor
  · intro ok
    obtain ⟨n,read,ok⟩ := unpack ok
    obtain ⟨_,safe,ok⟩ := unpack ok
    cases ok
    by_cases small : n < 9007199254740991
    · exact ⟨n,read,small,rfl⟩
    · rw [guard,ite_eq_right small] at safe
      cases safe
  · rintro ⟨n,read,small,rfl⟩
    refine repack read ?_
    have hit : (guard (n < 9007199254740991) : Option Unit) = some () := by
      rw [guard,ite_eq_left small]; rfl
    exact repack hit rfl

theorem increment_visible {r before after}
    (ok : Body.run r before .increment = some after) :
    (∃ n, counter r before = some n ∧ counter r after = some (n+1)) ∧
    ∀ s, s ≠ r → counter s after = counter s before := by
  obtain ⟨n,seen,_,rfl⟩ := increment_iff.mp ok
  exact ⟨⟨n,seen,recent _ _ _⟩,fun _ diff => isolated diff _ _⟩

theorem ordinary_activation {r before n} (x : String) (c : Chain) (v : Option Literal)
    (read : counter r before = some n) (small : n < 9007199254740991) :
    (compiled .ordinary r c v .increment).construct x before =
      some (.allocated x r .object,(r,n+1)::before) := by
  rw [Factory.construct]
  refine repack (ProtoRealm.guard_same _) ?_
  exact repack (increment_iff.mpr ⟨n,read,small,rfl⟩) rfl

theorem generator_activation {r before n} (x : String) (c : Chain) (v : Option Literal)
    (read : counter r before = some n) (small : n < 9007199254740991) :
    ∃ g done, (compiled .generator r c v .increment).call x = some g ∧
      g.parent = .allocated x r .generator ∧ g.pending = some .increment ∧
      g.advance before = some (done,(r,n+1)::before) ∧
      done.advance ((r,n+1)::before) = some (done,(r,n+1)::before) := by
  let p := Link.allocated x r .generator
  refine ⟨⟨p,r,some .increment⟩,⟨p,r,none⟩,rfl,rfl,rfl,?_,rfl⟩
  rw [Iterator.advance]
  exact repack (increment_iff.mpr ⟨n,read,small,rfl⟩) rfl

theorem created_no_effect {h : World} {x recipe t} (ok : h.declare x recipe = some t) :
    t.counters = h.counters ∧ h.get x = none ∧
    ∃ result, h.produce recipe = some result ∧ t.get x = some result := by
  rw [World.declare] at ok
  obtain ⟨_,absent,ok⟩ := unpack ok
  obtain ⟨value,constructed,ok⟩ := unpack ok
  cases ok
  have miss : h.get x = none := by
    cases host : h.get x with
    | none => rfl
    | some => rw [host] at absent; cases absent
  refine ⟨rfl,miss,value,constructed,?_⟩
  change lookupName x ((x,value)::h.env) = _
  rw [lookupName,ite_eq_left rfl]

theorem resume_effect {h : World} {x t} (ok : h.resume x = some t) :
    ∃ g next, h.get x = some (.iterator g) ∧
      g.advance h.counters = some (next,t.counters) ∧
      t.get x = some (.iterator next) ∧ next.pending = none ∧
      next.advance t.counters = some (next,t.counters) := by
  rw [World.resume] at ok
  obtain ⟨slot,read,ok⟩ := unpack ok
  cases slot with
  | iterator g =>
    obtain ⟨⟨next,values⟩,activated,ok⟩ := unpack ok
    cases ok
    refine ⟨g,next,read,activated,?_,generator_once activated⟩
    change lookupName x ((x,.iterator next)::h.env) = _
    rw [lookupName,ite_eq_left rfl]
  | _ => cases ok
end JsProof.Test262.FunctionOrigin
