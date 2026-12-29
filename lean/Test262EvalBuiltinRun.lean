import Test262EvalBuiltinChecks

/-!
An executable check with both directions. In particular, reading zero after deletion requires resolving the inherited length. The source's catch branch verifies the native TypeError instance and an actual rejected construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalBuiltin
open JsProof.Values JsProof.Objects
open GeneratorMeta (V Store World Role fn key num str)

inductive Profile where
  | ordinary | helper | direct
  deriving DecidableEq, Lean.ToExpr

inductive Program where
  | enumerable (attr final : Bool)
  | deletion (before after : Bool)
  | readonly
  | arity (expected : Nat)
  | cannotConstruct (expected : Bool)
  | absentPrototype
  | invalidPrivate (src : Text)
  deriving Lean.ToExpr

def Program.profile : Program → Profile
  | .readonly => .helper
  | .invalidPrivate _ => .direct
  | _ => .ordinary

def Program.checks : Program → Prop
  | .enumerable attr final => attr = false ∧ final = true
  | .deletion before after => before = true ∧ after = false
  | .arity n => num n = num 1
  | .cannotConstruct yes => yes = true
  | .invalidPrivate src => src = GeneratorMeta.ascii "o.#f"
  | .readonly | .absentPrototype => True

instance (p : Program) : Decidable p.checks := by
  cases p <;> unfold Program.checks <;> infer_instance

def approved (profile : Profile) (p : Program) := decide (p.profile = profile ∧ p.checks)

def Observed (strict : Bool) : Program → Prop
  | .enumerable attr result => attr = false ∧ result = true ∧ ∀ call, EnumerableCheck call
  | .deletion before after =>
    (world initial).has evalId lengthKey = some before ∧
      (Deletion.remove initial evalId lengthKey).map (Deletion.enforce strict) =
        some (.normal true,shortened) ∧
      (world shortened).has evalId lengthKey = some after ∧ num 0 ≠ .undef ∧
      ∀ call, Get call shortened evalId lengthKey (.object evalId) 2 (.normal (num 0),shortened)
  | .readonly => ∀ call, Probed call
  | .arity n => ∀ call, Get call initial evalId lengthKey (.object evalId) 1 (.normal (num n),initial)
  | .cannotConstruct yes => (∀ build, construct build = some (.typeError,initial)) ∧
      initial.node caught.1 = none ∧ (world caught.2).instanceTest (.object caught.1) 3 = some yes
  | .absentPrototype => ∀ call,
      Get call initial evalId prototypeKey (.object evalId) 3 (.normal .undef,initial)
  | .invalidPrivate src => SyntaxError src

def idle : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem checked_iff (strict : Bool) (p : Program) :
    p.checks ↔ Observed strict p := by
  cases p with
  | enumerable a b => exact ⟨fun p => ⟨p.1,p.2,enumerable⟩,fun r => ⟨r.1,r.2.1⟩⟩
  | deletion before after =>
    have yes := realm.2.2.2.2.2.1
    have no := (delete_then_lookup idle strict).2.1
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨yes,(delete_then_lookup idle strict).1,no,by decide +kernel,
        fun call => (delete_then_lookup call strict).2.2⟩
    · intro run
      exact ⟨Option.some.inj (run.1.symm.trans yes),Option.some.inj (run.2.2.1.symm.trans no)⟩
  | readonly => exact ⟨fun _ => probed,fun _ => True.intro⟩
  | arity n =>
    constructor
    · intro same call
      change num n = num 1 at same
      rw [same]
      exact length call
    · intro run
      have eq := (run idle).deterministic (length idle)
      exact Objects.Completion.normal.inj (Prod.mk.inj eq).1
  | cannotConstruct yes =>
    have example_ := not_constructor (fun _ _ _ _ => none)
    constructor
    · rintro rfl
      exact ⟨fun build => (not_constructor build).2.2.1,example_.2.2.2⟩
    · intro hit
      exact Option.some.inj (hit.2.2.symm.trans example_.2.2.2.2)
  | absentPrototype => exact ⟨fun _ => no_prototype,fun _ => True.intro⟩
  | invalidPrivate => exact syntax_iff.symm

def Runs (profile : Profile) (strict : Bool) (p : Program) :=
  p.profile = profile ∧ Observed strict p

theorem approved_iff : approved profile p = true ↔ Runs profile strict p := by
  rw [approved,decide_eq_true_eq,Runs,checked_iff strict]

end JsProof.Test262.EvalBuiltin
