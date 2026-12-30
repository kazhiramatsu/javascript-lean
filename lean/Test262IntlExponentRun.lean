import ObjectIntlExponentBound
import Test262IntlExponentNumber
import Test262IntlExponentRead
import Test262IntlExponentOutput

/-!
Keep the two constructions in source order. Every finite call has both a
scaled-decimal derivation and a valid ungrouped layout. The non-finite
branches bypass the notation algorithm and keep the ordinary sign policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlExponent
open Values Objects


open Intl.Exponent
open Intl.Sign (Site profile)

structure Call (loc : Site) (parts : Bool) (s : Scale) (x : Input) (v : Answer) : Prop where
  settings : Initialized s
  finite : ∀ n, x = .finite n → ∃ r,
    Scaled s.power slots n.decimal r ∧ (mantissa r).WellFormed ∧
    (mantissa r).whole.length ≤ 3 ∧ finish (profile loc) s x = notationParts (profile loc) r
  seen : Observed true (finish (profile loc) s x) parts v

theorem called (loc parts s x) :
    Call loc parts s x (answer parts (finish (profile loc) s x)) :=
  ⟨initialized s,fun n same => same.symm ▸ formatted (profile loc) s n,
    observed true parts _ (bounded ..)⟩

inductive Loop (loc : Site) (parts : Bool) : List Input → Table → Prop where
  | done : Loop loc parts [] []
  | next : Received x → Call loc parts .triple x a → Call loc parts .single x b →
      Loop loc parts xs ys → Loop loc parts (x::xs) ((a,b)::ys)

def outputs (loc : Site) (parts : Bool) (x : Input) : Answer × Answer :=
  (answer parts (finish (profile loc) .triple x),answer parts (finish (profile loc) .single x))

theorem completed (loc parts) (xs : List Input) :
    Loop loc parts xs (xs.map (outputs loc parts)) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih => exact .next (received x) (called ..) (called ..) ih

def verify (p : Program) := decide (arguments.map (outputs p.locale p.parts) = p.rows)

structure Passed (p : Program) : Prop where
  run : Loop p.locale p.parts arguments p.rows
  count : p.rows.length = 11

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  constructor
  · rw [← ok]; exact completed ..
  · rw [← ok,List.length_map];rfl

end JsProof.Test262.IntlExponent
