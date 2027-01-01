import FlowTemporalInvalidBinding

/-!
Temporal compare evaluates its other operand in both source orders.
Only a first-position valid object is converted to a fresh instance
before the failing string is inspected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

variable {f : Family} {first : Bool} {arg : Operand}

def ready (r : TemporalInvalid.Realm) (f : Family) (i : ObjectId) : Code S Unit :=
  .read fun w =>
    match w.internal i with
    | none => .blocked "missing Temporal slots"
    | some value => ensure (decide (value.family = f ∧ value.valid = true ∧
        w.heap.node i = some {prototype := some (r.prototype f)}))

theorem ready_iff : Runs sys (ready r f i) w () t ↔ Ready r w f i ∧ w = t := by
  rw [ready,Runs.read_iff]
  cases hit : w.internal i with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,eq,_⟩,_⟩; rw [hit] at eq; cases eq
  | some value =>
    constructor
    · intro ran
      obtain ⟨ok,eq⟩ := ensure_iff.mp ran
      exact ⟨⟨value,hit,of_decide_eq_true ok⟩,eq⟩
    · rintro ⟨⟨_,lookup,ok⟩,eq⟩
      cases Option.some.inj (hit.symm.trans lookup)
      exact ensure_iff.mpr ⟨decide_eq_true ok,eq⟩

def prior (r : TemporalInvalid.Realm) (i : ObjectId) : Bool → Code S Unit
  | true => .done ()
  | false =>
    .read fun w =>
      match w.internal i with
      | none => .blocked "missing comparison operand"
      | some value =>
        (Flow.Plan.action (fun t => t.create r.prototype value) "invalid comparison operand").bind
          fun _ => .done ()

theorem prior_run (before : BeforeString r w i first t) : Runs sys (prior r i first) w () t := by
  cases before with
  | first => exact .done
  | second hit created _ =>
    rw [prior,Runs.read_iff,hit]
    exact Runs.bind (Runs.action_iff.mpr created) .done

theorem prior_iff (ok : Ready r w f i) :
    Runs sys (prior r i first) w () t ↔ BeforeString r w i first t := by
  refine ⟨?_,prior_run⟩
  intro ran
  obtain ⟨_,proof,_⟩ := TemporalInvalid.before first ok
  obtain ⟨_,rfl⟩ := deterministic ran (prior_run proof)
  exact proof

theorem prior_preserves (before : BeforeString r w i first t) : w.extendsHeap t := by
  cases before with
  | first => exact World.unchanged _
  | second _ _ created => exact created.2.2.2.2.2.2

theorem test_step {A : Type} {out : A} {b : Bool} {f : Code S A} :
    Runs sys (seq (ensure b) f) w out t ↔ b = true ∧ Runs sys f w out t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,got,tail⟩
    obtain ⟨yes,rfl⟩ := ensure_iff.mp got
    exact ⟨yes,tail⟩
  · rintro ⟨yes,tail⟩
    exact ⟨_,ensure_iff.mpr ⟨yes,rfl⟩,tail⟩

def comparison (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId)
    (first : Bool) (other : Operand) : Code S Unit :=
  seq (ensure (decide (s.op = .compare))) ((operand r i other).bind fun j =>
    seq (ready r s.family j) (prior r j first))

theorem comparison_iff : Runs sys (comparison r s i first arg) w () t ↔
    Invoked r s i x w (.compare first arg) t := by
  rw [comparison,test_step,decide_eq_true_eq,Runs.bind_iff]
  constructor
  · rintro ⟨op,j,_,eval,tail⟩
    obtain ⟨_,test,continued⟩ := seq_iff.mp tail
    obtain ⟨good,rfl⟩ := ready_iff.mp test
    exact .compare op (operand_iff.mp eval) good ((prior_iff good).mp continued)
  · intro call
    cases call with
    | compare op eval good made =>
      exact ⟨op,_,_,operand_iff.mpr eval,
        seq_iff.mpr ⟨_,ready_iff.mpr ⟨good,rfl⟩,prior_run made⟩⟩

end JsProof.Test262.TemporalInvalidComposition
