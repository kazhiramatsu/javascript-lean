import Test262DateJSONTrackState

/-!
Read lexical count, this and arguments snapshots from the executed
event stream. These functions have no formal parameters. The length
and index descriptors below are shared by mapped and unmapped arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONTrack
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V)

inductive Claim where
  | count (getter : Bool) (n : Nat)
  | context (getter : Bool)
  | length (n : Nat)
  | first (text : Values.Text)
  deriving Lean.ToExpr

structure Program where
  plan : Plan
  claims : List Claim
  deriving Lean.ToExpr

def output : Plan → V
  | .getter => .undef
  | _ => .object 24

def target : Plan → ObjectId
  | .getter => 27
  | .ordinary .. => 28
  | .symbol .. => 29

def actuals : Plan → List V
  | .symbol .. => [Conversion.Exotic.argument (some .number)]
  | _ => []

def calls (plan : Plan) : List Event :=
  let iso := Event.mk 26 (.object 25) []
  let tracked := Event.mk (target plan) (.object 25) (actuals plan)
  match plan with
  | .getter => [iso,tracked]
  | _ => [tracked,iso]

def active (p : Plan) (getter : Bool) := if getter then 26 else target p

def records (events : List Event) (i : ObjectId) :=
  events.filter fun r => decide (r.fn = i)

theorem single (p : Plan) : records (calls p) (target p) =
    [⟨target p,.object 25,actuals p⟩] := by cases p <;> rfl

theorem getter_single : records (calls .getter) 26 = [⟨26,.object 25,[]⟩] := rfl

def args (e : Event) := Arguments.visible 7 e.args

theorem argument_length (e : Event) : (args e).own Assign.lengthKey =
    some (Arguments.size e.args.length) := Arguments.initial_length _ _

theorem first_argument (e : Event) (small : e.args.length ≤ Arrays.maxLength) :
    (args e).own (Assign.indexKey 0) =
      (Arguments.atIndex e.args 0).map Descriptor.fresh :=
  Arguments.initial_index _ _ _ small (by decide)

def claim (p : Plan) (events : List Event) : Claim → Bool
  | .count g n => decide ((records events (active p g)).length = n)
  | .context g =>
    match records events (active p g) with
    | [e] => decide (e.receiver = .object 25)
    | _ => false
  | .length n =>
    match records events (target p) with
    | [e] => decide ((args e).own Assign.lengthKey = some (Arguments.size n))
    | _ => false
  | .first s =>
    match records events (target p) with
    | [e] => decide ((args e).own (Assign.indexKey 0) =
        some (.fresh (.primitive (.text s))))
    | _ => false

inductive Observed (p : Plan) (events : List Event) : Claim → Prop where
  | count : (records events (active p g)).length = n → Observed p events (.count g n)
  | context : records events (active p g) = [e] → e.receiver = .object 25 →
      Observed p events (.context g)
  | length : records events (target p) = [e] →
      (args e).own Assign.lengthKey = some (Arguments.size n) → Observed p events (.length n)
  | first : records events (target p) = [e] →
      (args e).own (Assign.indexKey 0) = some (.fresh (.primitive (.text s))) →
      Observed p events (.first s)

theorem observed {p events c} (ok : claim p events c = true) : Observed p events c := by
  cases c with
  | count => exact .count (of_decide_eq_true ok)
  | context g =>
    rw [claim] at ok
    split at ok
    · exact .context (by assumption) (of_decide_eq_true ok)
    · cases ok
  | length n =>
    rw [claim] at ok
    split at ok
    · exact .length (by assumption) (of_decide_eq_true ok)
    · cases ok
  | first s =>
    rw [claim] at ok
    split at ok
    · exact .first (by assumption) (of_decide_eq_true ok)
    · cases ok

theorem every {p events rows} (ok : List.all rows (claim p events) = true) :
    ∀ c ∈ rows, Observed p events c := by
  induction rows with
  | nil => exact fun _ bad => by cases bad
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro x mem
    cases mem with
    | head => exact observed ok.1
    | tail _ rest => exact ih ok.2 x rest

def check (p : Program) : Bool :=
  match initial p.plan with
  | none => false
  | some h =>
    match ToJSON.run hooks h (.object 25) with
    | none => false
    | some (c,t) =>
      available h && decide (c = .normal (output p.plan)) &&
        decide (t.extra.events = calls p.plan) && p.claims.all (claim p.plan t.extra.events)

def Verified (p : Program) : Prop :=
  ∃ h t, initial p.plan = some h ∧ DateJSONRealm.Method.json.reads h ∧
    DateJSONRealm.Invocable h ∧ ToJSON.Steps hooks h (.object 25) (.normal (output p.plan),t) ∧
    t.extra.events = calls p.plan ∧ ∀ c ∈ p.claims, Observed p.plan t.extra.events c

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases start : initial p.plan with
  | none => rw [start] at ok; cases ok
  | some h =>
    rw [start] at ok
    dsimp only at ok
    cases sent : ToJSON.run hooks h (.object 25) with
    | none => rw [sent] at ok; cases ok
    | some out =>
      obtain ⟨c,t⟩ := out
      rw [sent] at ok
      dsimp only at ok
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq] at ok
      obtain ⟨⟨⟨live,rfl⟩,ordered⟩,claims⟩ := ok
      obtain ⟨member,invoked⟩ := ready live
      exact ⟨_,_,start,member,invoked,ToJSON.run_iff.mp sent,ordered,every claims⟩

end JsProof.Test262.DateJSONTrack
