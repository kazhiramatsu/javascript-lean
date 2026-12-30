import Test262IntlIterableFormat
import Test262IntlIterableReceiver

/-!
Join the general extraction and formatting laws to the parsed checks.
The only use of compareArray is on two empty arrays. For an ordinary
iteration, quantify over all selectors and larger execution budgets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open Intl.StringList (Items Extracted)
open Intl.ListParts (Select)

def invoke (m : Method) (b : Body) (sel : Select) (fuel : Nat) :=
  Outcome.after (consume b fuel) (finish m sel)

structure Observed (m : Method) (b : Body) (ck : Checks) (exit : Objects.Completion Items)
    (h : Memory) : Prop where
  iterator : ∃ n, n ≤ 8 ∧ Extracted (hooks b) symbol (initial b) source n (exit,h)
  declared : Verdict h ck.exit exit
  callbacks : StateChecks ck h
  effects : ∀ sel fuel, 8 ≤ fuel → ∃ result,
    invoke m b sel fuel = some result ∧ Completed m sel h ck.exit result ∧
    result.2.extra = h.extra ∧
    (∀ n, ck.count = some n → ∀ call, Get call result.2 iteratorId countKey source 1
      (.normal (number n),result.2)) ∧
    (ck.closed = true → ∀ call, Get call result.2 iteratorId closedKey source 1
      (.normal (flag true),result.2))

theorem observed_call {m : Method} {b ck x h}
    (ok : consume b 8 = some (x,h)) (yes : checks ck (x,h) = true) : Observed m b ck x h := by
  rw [checks,Bool.and_eq_true] at yes
  have done := verdict yes.2
  have fields := observed yes.1
  refine ⟨Intl.StringList.run_iff.mp ok,done,fields,?_⟩
  intro sel fuel le
  obtain ⟨result,eq,returned,preserve⟩ := completed done m sel
  have actual : consume b fuel = some (x,h) := Intl.StringList.increase ok le
  rw [invoke,actual]
  exact ⟨result,eq,returned,preserve.1,fun _ found => fields.countRead _ found _ preserve,
    fun checked => fields.closeRead checked _ preserve⟩

def verify (array : Bool) : Program → Bool
  | .empty m => decide (array = decide (m = .parts))
  | .observe _ b ck =>
    !array && match consume b 8 with
      | none => false
      | some out => checks ck out

def Passed (array : Bool) : Program → Prop
  | .empty .format => array = false ∧ Access.Receiver .format ∧
    ∀ s h ops, missing .format s h ops = some (.normal (.primitive (.text [])),h)
  | .empty .parts => array = true ∧ Access.Receiver .parts ∧
    ∀ s h ops, ∃ t, missing .parts s h ops = some (.normal (.object h.nodes.length),t) ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length =
        some (Arrays.build (some arrayProto) 0 []) ∧
      ∀ call, Get call t h.nodes.length Assign.lengthKey (.object h.nodes.length) 1
        (.normal (number 0),t)
  | .observe m b ck => array = false ∧ Access.Receiver m ∧ ∃ x h, Observed m b ck x h

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  cases p with
  | empty m =>
    rw [verify,decide_eq_true_eq] at ok
    cases m with
    | format => exact ⟨ok,Access.receiver _,empty_text⟩
    | parts => exact ⟨ok,Access.receiver _,empty_parts⟩
  | observe m b ck =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    refine ⟨ok.1,Access.receiver _,?_⟩
    have actual := ok.2
    cases eq : consume b 8 with
    | none => rw [eq] at actual;cases actual
    | some out =>
      cases out with
      | mk x h =>
        rw [eq] at actual
        exact ⟨x,h,observed_call eq actual⟩

end JsProof.Test262.IntlIterable
