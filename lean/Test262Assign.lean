import Test262AssignRead
import Test262AssignExec

/-! Whole-script judgment for the ordinary Object.assign fragment.
Declarations and observations use a fresh Script environment. Every
invocation has a derivation in the internal-method semantics, including
those that resume from an assert.throws callback. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Assignments
open Values

def Performs (compare : Bool) (h : Realm) (s : Statement) (after : Realm) : Prop :=
  match s with
  | .invoke a usage => Invoked h a usage after
  | _ => simple compare h s = some after

theorem step_iff (compare : Bool) (h : Realm) (s : Statement) (after : Realm) :
    step compare h s = some after ↔ Performs compare h s after := by
  cases s with
  | invoke => exact invoke_iff _ _ _ _ _
  | _ => rfl

theorem Performs.observed {compare : Bool} {h after : Realm} {obs : Observation} {want : Atom}
    (ok : Performs compare h (.same obs want) after) :
    h = after ∧ ∃ actual, obs.eval h = some actual ∧ expected h want = some actual := by
  change simple _ _ _ = _ at ok
  rw [simple] at ok
  cases seen : obs.eval h with
  | none => rw [seen] at ok; cases ok
  | some actual =>
    rw [seen] at ok
    cases demanded : expected h want with
    | none => rw [demanded] at ok; cases ok
    | some value =>
      rw [demanded] at ok
      change (do guard (Properties.same actual value); pure h) = some after at ok
      cases checked : Properties.same actual value with
      | false => rw [checked] at ok; cases ok
      | true =>
        rw [checked] at ok
        cases ok
        cases (Properties.same_iff _ _).mp checked
        exact ⟨rfl,_,rfl,rfl⟩

def execute (compare : Bool) (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: tail => (step compare h s).bind (fun next => execute compare next tail)

inductive Sequence (compare : Bool) : Realm → List Statement → Realm → Prop where
  | done : Sequence compare h [] h
  | next : Performs compare h s next → Sequence compare next tail after →
      Sequence compare h (s :: tail) after

theorem execute_iff (compare : Bool) (h : Realm) (ss : List Statement) (after : Realm) :
    execute compare h ss = some after ↔ Sequence compare h ss after := by
  induction ss generalizing h with
  | nil =>
    exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Objects.Assign.bind_some_iff]
    constructor
    · rintro ⟨state,first,rest⟩
      exact .next ((step_iff _ _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {compare : Bool} {h final₁ final₂ : Realm} {ss : List Statement}
    (left : Sequence compare h ss final₁) (right : Sequence compare h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _ _).mpr left).symm.trans ((execute_iff _ _ _ _).mpr right))

def Statement.invokes : Statement → Bool
  | .invoke .. => true
  | _ => false

def Statement.asserts : Statement → Bool
  | .same .. | .absent .. | .compare .. | .invoke _ (.throws _) => true
  | _ => false

def Statement.compares : Statement → Bool
  | .compare .. => true
  | _ => false

def Selected (compare : Bool) (ss : List Statement) : Prop :=
  ss.any Statement.invokes = true ∧ ss.any Statement.asserts = true ∧ ss.any Statement.compares = compare

def Completes (compare : Bool) (ss : List Statement) : Prop :=
  Selected compare ss ∧ ∃ final, Sequence compare initial ss final

def check (compare : Bool) (ss : List Statement) : Bool :=
  ss.any Statement.invokes && ss.any Statement.asserts &&
    decide (ss.any Statement.compares = compare) && (execute compare initial ss).isSome

theorem completes_iff (compare : Bool) (ss : List Statement) :
    check compare ss = true ↔ Completes compare ss := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨call,test⟩,helper⟩,ok⟩
    cases result : execute compare initial ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨⟨call,test,helper⟩,_,(execute_iff _ _ _ _).mp result⟩
  · rintro ⟨⟨call,test,helper⟩,after,steps⟩
    rw [(execute_iff _ _ _ _).mpr steps]
    exact ⟨⟨⟨call,test⟩,helper⟩,rfl⟩

def Pass (compare strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes compare ss

theorem pass (compare : Bool) {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check compare ss = true) (strict : Bool) :
    Pass compare strict (script strict src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strict,parsed,nonempty,
    (completes_iff compare ss).mp ok⟩

end JsProof.Test262.Assignments
