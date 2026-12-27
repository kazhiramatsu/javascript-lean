import Test262TypedArrayConversionStep

/-! For each visited row the callback either returns early under an
explicit constructor guard or executes all actions and assertions.
The three private SAB variants run in source, target and both order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConversion
open Objects DataViews
open ByteConversions (Field Row)
open Values (Datum)

def Action.active : Action → Field → Bool
  | .copy,f => decide (f ≠ .float64)
  | .shared,f => throughInt f
  | _,_ => true

def Action.count : Action → Nat
  | .shared => 3
  | _ => 1

theorem active_byte (a : Action) : a.active .uint8 = true :=
  by cases a <;> rfl

inductive Claim where
  | converted | initial | null
  deriving Repr, Lean.ToExpr

def Claim.value (y : Datum) : Claim → Datum
  | .converted => y
  | .initial => seed y
  | .null => .null

def Claim.expected : Claim → Bool
  | .converted => true
  | _ => false

def asserted (y : Datum) (c : Claim) := Properties.same (.primitive (c.value y)) (.primitive y)

structure Program where
  action : Action
  claims : List Claim
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  decide (p.claims.length = p.action.count) && p.claims.all Claim.expected

theorem assertions {f : Field} {x y : Datum} (ok : Row f x y) (cs : List Claim) :
    cs.all (asserted y) = cs.all Claim.expected := by
  obtain ⟨n,rfl⟩ := numeric ok
  have each (c : Claim) : asserted (.number n) c = c.expected := by
    cases c with
    | converted => exact (Properties.same_iff _ _).mpr rfl
    | null => rfl
    | initial =>
      apply Bool.eq_false_iff.mpr
      intro yes
      have eq := (Properties.same_iff _ _).mp yes
      exact seed_nontrivial (.number n) (Objects.Value.primitive.inj eq)
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.all_cons,List.all_cons,each,ih]

inductive Pairs (little : Bool) (f : Field) (x y : Datum) : List (Bool × Bool) → Prop where
  | nil : Pairs little f x y []
  | next : Copied little (fresh .int32 src) (successor (fresh .int32 src) f dst) x y →
      Pairs little f x y rest → Pairs little f x y ((src,dst) :: rest)

inductive Performed (little : Bool) (f : Field) (x y : Datum) : Action → Prop where
  | skipped {a : Action} : a.active f = false → Performed little f x y a
  | construct : Written (fresh f) little x y zeros k → Performed little f x y .construct
  | replace : Written (fresh f) little (seed y) (seed y) zeros h →
      Mutates (fresh f) little x y h k how → Performed little f x y (.replace how)
  | map : Mapped little (fresh f) x y → Performed little f x y .map
  | copy : Copied little (fresh .float64) (successor (fresh .float64) f) x y →
      Performed little f x y .copy
  | shared : Pairs little f x y [(true,false),(false,true),(true,true)] →
      Performed little f x y .shared

theorem perform {f : Field} {x y : Datum} (row : Row f x y) (a : Action) (little : Bool) :
    Performed little f x y a := by
  cases active : a.active f with
  | false => exact .skipped active
  | true =>
    cases a with
    | construct =>
      obtain ⟨_,effect⟩ := (available f).write row little zeros
      exact .construct effect
    | replace how =>
      obtain ⟨h,init⟩ := (available f).write (seed_survives _ y) little zeros
      obtain ⟨_,effect⟩ := (available f).write row little h
      exact .replace init (mutation how effect)
    | map => exact .map (mapped row little)
    | copy => exact .copy (via_float64 (of_decide_eq_true active) row little)
    | shared =>
      have transfer := via_shared active row little
      exact .shared (.next (transfer true false) (.next (transfer false true)
        (.next (transfer true true) .nil)))

end JsProof.Test262.TypedArrayConversion
