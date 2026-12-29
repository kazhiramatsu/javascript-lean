import Test262DatePoisonCall

/-!
Every suffix expression runs before any conversion, including those
whose values will never be coerced. Successive assert.throws callbacks
operate on the heap left by earlier catches.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePoison
open Objects Objects.Dates
open GeneratorMeta (V)
open DateFailure (raised)

inductive Evaluated : State → List Nat → List V → State → Prop where
  | nil : Evaluated w [] [] w
  | cons : Built w n j f k t → Evaluated t xs vs u →
      Evaluated w (n::xs) (.object j::vs) u

variable {w t u : State}

theorem Built.fields {n j f k} (done : Built w n j f k t) :
    Instance n t j f k ∧ w.extendsHeap t :=
  done.2.2.2.2.2.2.2.2

theorem evalAll (pre : Ready w) (xs : List Nat) :
    ∃ vs t, Evaluated w xs vs t ∧ xs.length = vs.length ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,.nil,rfl,World.refl w⟩
  | cons n xs ih =>
    obtain ⟨j,f,k,t,done⟩ := build pre n
    obtain ⟨vs,u,more,same,ext⟩ := ih (pre.keep done.fields.2)
    exact ⟨_,_,.cons done more,congrArg Nat.succ same,World.append done.fields.2 ext⟩

structure Row where
  before : List Epoch
  firstBad : Nat
  later : List Nat
  expectsHarness : Bool
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def Row.ok (r : Row) :=
  decide (r.before.length + 1 + r.later.length ≤ 7) &&
    r.before.all Epoch.safe && r.expectsHarness

def check (p : Program) := decide (p.isEmpty = false) && p.all Row.ok

def Checked (r : Row) (w z : State) :=
  ∃ j f k t u vs, Built w r.firstBad j f k t ∧
    Evaluated t r.later vs u ∧ r.before.length + 1 + vs.length ≤ 7 ∧
    Instance r.firstBad u j f k ∧ Stopped r.before u j f vs ∧
    z = raised harness u ∧ r.expectsHarness = true

theorem checked {r : Row} (pre : Ready w) (ok : r.ok = true) :
    ∃ z, Checked r w z ∧ w.extendsHeap z := by
  obtain ⟨ok,kind⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,safe⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨j,f,k,t,done⟩ := build pre r.firstBad
  obtain ⟨vs,u,more,same,ext⟩ := evalAll (pre.keep done.fields.2) r.later
  have old := World.append done.fields.2 ext
  have here := pre.keep old
  have active := done.fields.1.keep ext
  exact ⟨_,⟨j,f,k,t,u,vs,done,more,(by rw [← same];exact of_decide_eq_true size),
    active,stopped here active safe vs,rfl,kind⟩,
    World.append old (DateFailure.caught here.error).2⟩

inductive Sequence : State → Program → State → Prop where
  | empty {a} : Sequence a [] a
  | row {a b c r rs} : Checked r a b → Sequence b rs c → Sequence a (r::rs) c

theorem sequence {rs} (pre : Ready w) (ok : List.all rs Row.ok = true) :
    ∃ t, Sequence w rs t ∧ w.extendsHeap t := by
  induction rs generalizing w with
  | nil => exact ⟨_,.empty,World.refl _⟩
  | cons r rs ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,done,ext⟩ := checked pre head
    obtain ⟨u,more,post⟩ := ih (pre.keep ext) tail
    exact ⟨_,.row done more,World.append ext post⟩

def Verified (p : Program) :=
  p.isEmpty = false ∧ ∃ u, Sequence initial p u ∧ initial.extendsHeap u

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true first,sequence ready rest⟩

end JsProof.Test262.DatePoison
