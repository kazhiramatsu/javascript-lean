import Test262ProxyPrototype

/-!
A finite derivation is insensitive to all increases in the dispatch
budget. Both abrupt completions and normal results preserve their
exact trace, allocation identities and post-trap store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Extends (a b : Machine) : Prop :=
  ∀ {s i q out}, a s i q = some out → b s i q = some out

theorem proceed_more {a b : V → World → Option Action}
    (more : ∀ {v t out}, a v t = some out → b v t = some out)
    {mid out} (done : proceed mid a = some out) : proceed mid b = some out := by
  obtain ⟨r,es,t⟩ := mid
  cases r with
  | abrupt => exact done
  | normal v =>
    rw [proceed] at done ⊢
    obtain ⟨_,hit,done⟩ := unpack done
    exact repack (more hit) done

variable {a b : Machine}

theorem Extends.prototype (more : Extends a b) {s i m p answer out}
    (hit : prototypeCheck a s i m p answer = some out) :
    prototypeCheck b s i m p answer = some out := by
  rw [prototypeCheck] at hit ⊢
  obtain ⟨_,status,hit⟩ := unpack hit
  refine repack (more status) ?_
  refine proceed_more ?_ hit
  intro v t r ok'
  obtain ⟨checked,flag',ok'⟩ := unpack ok'
  refine repack flag' ?_
  cases checked with
  | true => exact ok'
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at ok' ⊢
    obtain ⟨_,current,ok'⟩ := unpack ok'
    exact repack (more current) ok'

theorem Extends.extensible (more : Extends a b) {s i m required answer out}
    (hit : extensibleCheck a s i m required answer = some out) :
    extensibleCheck b s i m required answer = some out := by
  rw [extensibleCheck] at hit ⊢
  obtain ⟨_,status,hit⟩ := unpack hit
  exact repack (more status) hit

theorem Extends.post (more : Extends a b) {i q v s out}
    (hit : validate a i q v s = some out) : validate b i q v s = some out := by
  cases q with
  | get =>
    rw [validate] at hit ⊢
    cases valid : (asProto v).isSome with
    | true => rw [valid] at hit; rw [ite_eq_left rfl] at hit ⊢; exact more.prototype hit
    | false => rw [valid] at hit; rw [ite_eq_right Bool.false_ne_true] at hit ⊢; exact hit
  | set =>
    rw [validate] at hit ⊢
    cases claim : Properties.truthy v with
    | true => rw [claim] at hit; rw [ite_eq_left rfl] at hit ⊢; exact more.prototype hit
    | false => rw [claim] at hit; rw [ite_eq_right Bool.false_ne_true] at hit ⊢; exact hit
  | extensible => exact more.extensible hit
  | prevent =>
    rw [validate] at hit ⊢
    cases claim : Properties.truthy v with
    | true => rw [claim] at hit; rw [ite_eq_left rfl] at hit ⊢; exact more.extensible hit
    | false => rw [claim] at hit; rw [ite_eq_right Bool.false_ne_true] at hit ⊢; exact hit

theorem Extends.layer (more : Extends a b) :
    Extends (ProxyPrototype.layer a) (ProxyPrototype.layer b) := by
  intro s i q out done
  apply layer_iff.mpr
  cases layer_iff.mp done with
  | ordinary path hit => exact .ordinary path hit
  | forward path hit => exact .forward path (more hit)
  | getter path => exact .getter path
  | abrupt path hit => exact .abrupt path hit
  | returned path trapped checked => exact .returned path trapped (more.post checked)

theorem one_more (fuel : Nat) : Extends (drive fuel) (drive (fuel+1)) := by
  induction fuel with
  | zero =>
    intro s i q out bad'
    cases bad'
  | succ fuel ih => exact ih.layer

theorem drive_more {fuel : Nat} {s i q out} (hit : drive fuel s i q = some out)
    (extra : Nat) : drive (fuel + extra) s i q = some out := by
  induction extra with
  | zero => exact hit
  | succ extra ih => exact one_more (fuel+extra) ih

theorem budgets_agree {m n s i q left right}
    (h : drive m s i q = some left) (k : drive n s i q = some right) : left = right := by
  have a' := drive_more h n
  have b' := drive_more k m
  rw [Nat.add_comm m n] at a'
  exact Option.some.inj (a'.symm.trans b')

theorem walk_more {fuel : Nat} {s i expected out}
    (hit : walk expected fuel s i = some out) (extra : Nat) :
    walk expected (fuel + extra) s i = some out := by
  induction fuel generalizing s i out with
  | zero => cases hit
  | succ n ih =>
    rw [Nat.succ_add,walk]
    rw [walk] at hit
    obtain ⟨_,read,hit⟩ := unpack hit
    refine repack read ?_
    refine proceed_more ?_ hit
    intro v t r ok'
    obtain ⟨parent,check,ok'⟩ := unpack ok'
    refine repack check ?_
    cases parent with
    | none => exact ok'
    | some p =>
      dsimp only at ok' ⊢
      cases yes : p == expected with
      | true => rw [yes] at ok'; rw [ite_eq_left rfl] at ok' ⊢; exact ok'
      | false => rw [yes] at ok'; rw [ite_eq_right Bool.false_ne_true] at ok' ⊢; exact ih ok'
end JsProof.Test262.ProxyPrototype
