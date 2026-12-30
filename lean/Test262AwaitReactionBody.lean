import Test262AwaitReactionResolve
import NumberPrecision

/-!
Evaluation at the await boundary, the saved local and post-resumption assertions. Arithmetic stays inside the exact natural subdomain of binary64. A disjunction reads the right operand but performs no implicit second Await.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitReaction
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open Deferred (Batch Driver Transition Execution)

inductive Program where
  | inert (n : Nat)
  | raised
  | delivered (value expected : Nat)
  | rejected
  | product (x v expected : Nat)
  | postfix (x yExpected xExpected : Nat)
  | disjunction (initial poison expected : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Check where
  | same (actual expected : Async.Value)
  | truth (actual : Async.Value)
  deriving Repr, DecidableEq

def Check.passed : Check → Bool
  | .same x y => x.same y
  | .truth x => x.same (.scalar (.flag true))

def Check.Valid : Check → Prop
  | .same x y => x = y
  | .truth x => x = .scalar (.flag true)

theorem valid_iff : ∀ c : Check, c.passed = true ↔ c.Valid
  | .same x y => Async.Value.same_iff x y
  | .truth x => Async.Value.same_iff x _

def failed : Async.Outcome := .rejected (.testError 0)

/-- As soon as an assertion fails, stop issuing comparisons and reject the async function. -/
def verify : List Check → List Check × Async.Outcome
  | [] => ([],unitResult)
  | c::cs =>
    if c.passed then
      let (rest,result) := verify cs
      (c::rest,result)
    else ([c],failed)

theorem verified_all {cs : List Check} {seen : List Check} :
    verify cs = (seen,unitResult) ↔ seen = cs ∧ ∀ c ∈ cs, c.Valid := by
  induction cs generalizing seen with
  | nil =>
    constructor
    · intro h;cases h;exact ⟨rfl,fun _ h => by cases h⟩
    · rintro ⟨rfl,_⟩; rfl
  | cons c cs ih =>
    rw [verify]
    by_cases good : c.passed = true
    · rw [ite_eq_left good]
      constructor
      · intro ok
        cases hs : verify cs with
        | mk later out =>
          rw [hs] at ok; cases ok
          obtain ⟨rfl,rest⟩ := ih.mp hs
          refine ⟨rfl,?_⟩
          intro a mem
          cases mem with
          | head => exact (valid_iff _).mp good
          | tail _ inRest => exact rest _ inRest
      · rintro ⟨rfl,valid⟩
        rw [ih.mpr ⟨rfl,fun a ha => valid a (.tail _ ha)⟩]
    · rw [ite_eq_right good]
      constructor
      · intro h; cases h
      · intro h; exact (good ((valid_iff c).mpr (h.2 c (.head _)))).elim

def asText (s : Text) := Async.Value.scalar (.text s)

structure Pause where
  input : Operand
  localX : Async.Value := .scalar .undef
  deriving Repr, DecidableEq

def prepare : Program → Pause
  | .inert n => {input := .ordinary (.inert n)}
  | .raised => {input := .ordinary (.callable .raise)}
  | .delivered n _ => {input := .ordinary (.callable (.deliver n))}
  | .rejected => {input := .native abrupt}
  | .product n v _ => ⟨.native (.fulfilled (numeric v)),numeric n⟩
  | .postfix n _ _ => ⟨.direct (.number (.ofNat n)),numeric (n+1)⟩
  | .disjunction s _ _ => ⟨.direct (.flag false),asText s⟩

def disjoin (left : Async.Value) : Async.Value := if left.truth then left else receiver

/-- An exception delivered to the catch binds the actual object; no new Error replaces it. -/
def handle : Async.Outcome → List Check
  | .rejected x => [.same x reason,.truth (.scalar (.flag true))]
  | .fulfilled _ => [.truth (.scalar (.flag false))]

def probes (p : Program) (x : Async.Value) (r : Async.Outcome) : Option (List Check × Async.Outcome) := do
  match p,r with
  | .raised,_ | .rejected,_ => pure (verify (handle r))
  | _,.rejected e => pure ([],.rejected e)
  | .inert _,.fulfilled identity => pure (verify [.same identity receiver])
  | .delivered _ expected,.fulfilled answer => pure (verify [.same answer (numeric expected)])
  | .postfix _ y n,.fulfilled old => pure (verify [.same old (numeric y),.same x (numeric n)])
  | .product a b expected,.fulfilled answer =>
    guard (x = numeric a ∧ answer = numeric b ∧ a ≤ 999999 ∧ b ≤ 999999)
    pure (verify [.same (numeric (b*a)) (numeric expected)])
  | .disjunction _ _ expected,.fulfilled left =>
    guard (disjoin left = receiver)
    pure (verify [.same x (asText expected)])

theorem caught_iff : verify (handle r) = (observed,unitResult) ↔
    r = abrupt ∧ observed = [.same reason reason,.truth (.scalar (.flag true))] := by
  rw [verified_all]
  cases r with
  | fulfilled v =>
    constructor
    · intro h;have impossible := h.2 _ (.head _);cases impossible
    · intro h;cases h.1
  | rejected e =>
    constructor
    · intro h
      have eq : e = reason := h.2 _ (.head _)
      subst e; exact ⟨rfl,h.1⟩
    · rintro ⟨eq,rfl⟩;cases eq; exact (verified_all.mp rfl)

def Exact (n : Nat) := (Number.ofNat n).finiteUnits = some (false,n*2^1074)

theorem exact_product {a b : Nat} (x : a ≤ 999999) (y : b ≤ 999999) :
    Exact a ∧ Exact b ∧ Exact (b*a) :=
  ⟨Number.natural_exact (Nat.le_trans x (by decide)),
   Number.natural_exact (Nat.le_trans y (by decide)),
   Number.natural_exact (Nat.le_trans (Nat.mul_le_mul y x) (by decide))⟩

theorem exact_postfix {n : Nat} (x : n ≤ 999999) (u v : Nat) :
    (prepare (.postfix n u v)).input = .direct (.number (.ofNat n)) ∧
    (prepare (.postfix n u v)).localX = numeric (n+1) ∧
    Exact n ∧ Exact (n+1) :=
  ⟨rfl,rfl,Number.natural_exact (Nat.le_trans x (by decide)),
    Number.natural_exact (Nat.le_trans (Nat.succ_le_succ x) (by decide))⟩

theorem or_value (s poison expected : Text) :
    prepare (.disjunction s poison expected) = ⟨.direct (.flag false),asText s⟩ ∧
    disjoin (.scalar (.flag false)) = receiver ∧
    probes (.disjunction s poison expected) (asText s) (.fulfilled (.scalar (.flag false))) =
      some (verify [.same (asText s) (asText expected)]) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AwaitReaction
