import Test262DateStaticsRealm

/-!
An omitted property in the small heap never proves absence. A direct
hasOwnProperty claim is admissible only for represented Date slots
or the two known inherited names. now may yield any valid time value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateStatics
open Objects
open GeneratorMeta (V num str ascii)
open Values (Text)

inductive Row where
  | own (s : Text) (b : Bool)
  | parent (b : Bool)
  | length (n : Nat)
  | now (s : Text)
  deriving Repr, Lean.ToExpr

abbrev Program := List Row

def known (s : Text) :=
  (owner.own (.string s)).isSome || decide (s = ascii "isPrototypeOf") ||
    decide (s = ascii "hasOwnProperty")

def Row.ok : Row → Bool
  | .own s b => known s && decide (OwnCheck.Probe.answer .hasOwnProperty
      (owner.own (.string s)) = b)
  | .parent b => b
  | .length n => decide (num 7 = num n)
  | .now s => decide (str "number" = .primitive (.text s))

def check (p : Program) := decide (p.isEmpty = false) && p.all Row.ok

def Observed : Row → Prop
  | .own s b => known s = true ∧ Loads 5 "hasOwnProperty" (.object 3) 3 ∧ Own s b
  | .parent b => Loads 2 "isPrototypeOf" (.object 4) 2 ∧
    ∀ r, Lineage.isPrototypeOf r state (.object 2) (.object 5) = some (.normal b,state)
  | .length n => Loads 5 "length" (num n)
  | .now s => Loads 5 "now" (.object 7) ∧
    ∀ (n : Int), (Dates.Epoch.finite n).Valid → ∀ calls,
      IntrinsicType.typeOf calls (.primitive (.number (.ofInt n))) = .primitive (.text s)

theorem observed {row} (ok : Row.ok row = true) : Observed row := by
  cases row with
  | own s b =>
    obtain ⟨inScope,e⟩ := Bool.and_eq_true_iff.mp ok
    cases of_decide_eq_true e
    exact ⟨inScope,ready.own,own s⟩
  | parent b => cases ok; exact ⟨ready.ancestor,parent⟩
  | length n =>
    change Loads 5 "length" (num n)
    rw [← of_decide_eq_true ok]
    exact ready.length
  | now s => exact ⟨ready.nowFn,fun _ _ _ => of_decide_eq_true ok⟩

def Verified (p : Program) : Prop :=
  Ready ∧ p.isEmpty = false ∧ ∀ row ∈ p, Observed row

theorem allRows {p : Program} (hit : p.all Row.ok = true) :
    ∀ row ∈ p, Observed row := by
  induction p with
  | nil => intro _ h; cases h
  | cons a as ih =>
    rw [List.all_cons] at hit
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp hit
    intro row member
    cases member with
    | head => exact observed ok
    | tail _ rest => exact ih more row rest

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨ready,of_decide_eq_true nonempty,allRows all⟩

end JsProof.Test262.DateStatics
