import Test262OperatorTypeofExpression

/-!
Each assertion compares the typeof result by string value and leaves the updated heap for the next expression. The result is uniform over arbitrary per-expression Date strings. Proxy records have their own shared state and fixed evaluation order. The separate dynamic gate admits exactly the scripts that construct a function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorTypeof
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open IntrinsicType (typeOf)
open AnnexProperty (allowed permit)

open ObjectBox (Brand World)
open AccessorCatalogue (resolve Resolved)

structure Site where
  subject : Expr
  expected : Text
  message : Text
  deriving Lean.ToExpr

def Site.value (q : Site) : V := .primitive (.text q.expected)

/-- At each date call the host may supply a different string. -/
abbrev Clock := Nat → Text

inductive Series (clock : Clock) : Nat → World → List Site → World → Prop where
  | done : Series clock i h [] h
  | step : Observed (clock i) h q.subject q.value t →
      Series clock (i+1) t qs u → Series clock i h (q::qs) u

def run : World → List Site → Option World
  | h,[] => some h
  | h,q::qs => do
    let (v,t) ← observe [] h q.subject
    guard (v = q.value)
    run t qs

theorem run_iff {h t : World} {qs : List Site} (clock : Clock) (i : Nat) :
    run h qs = some t ↔ Series clock i h qs t := by
  induction qs generalizing h i with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,head,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      rw [allowed same,clock_irrelevant [] (clock i)] at head
      exact .step (observe_iff.mp head) ((ih (i+1)).mp ok)
    · intro steps
      cases steps with
      | step head rest =>
        have observed := observe_iff.mpr head
        rw [clock_irrelevant (clock i) []] at observed
        exact repack observed (repack (permit rfl) ((ih (i+1)).mpr rest))

theorem same_end {c d i j h t u qs} (a : Series c i h qs t) (b : Series d j h qs u) :
    t = u := Option.some.inj (((run_iff c i).mpr a).symm.trans ((run_iff d j).mpr b))

theorem split {clock i h t qs rs} (run : Series clock i h (qs ++ rs) t) :
    ∃ u, Series clock i h qs u ∧ Series clock (i+qs.length) u rs t := by
  induction qs generalizing h i with
  | nil => exact ⟨_,.done,run⟩
  | cons q qs ih =>
    cases run with
    | step first rest =>
      obtain ⟨u,a,b⟩ := ih rest
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
      exact ⟨u,.step first a,b⟩

inductive Program where
  | series (sites : List Site)
  | proxy (p : Proxy.Plan)
  deriving Lean.ToExpr

def Program.dynamic : Program → Bool
  | .series qs => qs.any (fun q => q.subject.dynamic)
  | .proxy _ => false

def check (allow : Bool) (p : Program) :=
  decide (p.dynamic = allow) && match p with
    | .series qs => !qs.isEmpty && (run initial qs).isSome
    | .proxy plan => (Proxy.run plan).isSome

def Verified (allow : Bool) (p : Program) : Prop :=
  p.dynamic = allow ∧ match p with
    | .series qs => qs.isEmpty = false ∧ ∃ t, ∀ c, Series c 0 initial qs t
    | .proxy plan => ∃ t, Proxy.Ran plan t

theorem check_iff {allow p} : check allow p = true ↔ Verified allow p := by
  unfold check Verified
  rw [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases p with
  | series qs =>
    rw [Bool.and_eq_true,Bool.not_eq_true']
    apply and_congr_right
    intro _
    constructor
    · intro ok
      cases done : run initial qs with
      | none => rw [done] at ok; cases ok
      | some t => exact ⟨t,fun c => (run_iff ..).mp done⟩
    · rintro ⟨t,ok⟩
      rw [(run_iff (fun _ => []) 0).mpr (ok _)]
      rfl
  | proxy plan =>
    change (Proxy.run plan).isSome = true ↔ ∃ t, Proxy.Ran plan t
    constructor
    · intro ok
      cases done : Proxy.run plan with
      | none => rw [done] at ok; cases ok
      | some t => exact ⟨t,Proxy.run_iff.mp done⟩
    · rintro ⟨t,ok⟩
      rw [Proxy.run_iff.mpr ok]; rfl

end JsProof.Test262.OperatorTypeof
