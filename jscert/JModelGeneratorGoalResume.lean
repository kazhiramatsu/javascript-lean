import JModelGeneratorGoalThrow

/-!
The combined early error escapes through the outer generator's first
next request. The instruction installing the new iterator precedes
lookup. It runs the parser in the staged store and closes the activation
before the assertion inspects the thrown object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.DynamicGoal
open Test262 GeneratorGoal GeneratorNext
open GeneratorMeta (V Store)
open GeneratorEnter (stage calls make)
open Flow (Runs)
open Flow.Linear (Code)
open Flow.Linear.Port (includeCode)
open Values (Text)

abbrev Activation := GeneratorPause.State Unit Store
abbrev Task := PlanFor Unit Store

def actions (xs : List Text) : Unit → Code Store V :=
  fun _ => raiseAt true .generator xs .combined

theorem fits (xs : List Text) :
    GeneratorControlComposition.Fits (GeneratorGoal.run xs) (actions xs) :=
  fun _ _ => signalled _ _ _ _

abbrev system (xs : List Text) :=
  GeneratorControlComposition.engine (memory (χ := Unit)) (actions xs)

def beginAt (h : Store) : Activation := ⟨.start evaluation,h⟩

def raisedAt (h : Store) : Activation := ⟨.closed,(thrown h).2⟩

variable {h : Store} {xs : List Text} {c : Objects.Completion Objects.ObjectId} {t : Activation}

theorem escaped : Runs (system xs) (GeneratorNext.resume make .undef) (beginAt h) c t ↔
    SyntaxError .generator xs .combined ∧ c = .throwValue (.object (thrown h).1) ∧
      t = raisedAt h := by
  rw [GeneratorNext.resumed (fits xs) 0,GeneratorPause.resumed_iff,← GeneratorPause.observed_iff]
  unfold GeneratorPause.invoke
  dsimp only [beginAt,GeneratorPause.Stage.continueWith,evaluation]
  rw [GeneratorControl.drive]
  cases result : GeneratorGoal.run xs h () with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨reason,_⟩
      have ok := (signal_iff (h := h)).mpr reason
      rw [GeneratorGoal.run,ok] at result
      cases result
  | some pair =>
    obtain ⟨v,u⟩ := pair
    have issued : AsyncMachine.Ends (actions xs ()) h v u :=
      AsyncMachine.relation.mpr (Flow.Linear.runs_iff.mpr ((fits xs () h).trans result))
    obtain ⟨reason,rfl,rfl⟩ := raised.mp issued
    constructor
    · intro ok; cases ok; exact ⟨reason,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩; rfl

def stageReceiver : Task Unit :=
  (includeCode memory GeneratorInvocation.allocate).bind fun ticket =>
    includeCode memory (GeneratorInvocation.lookup ticket)

theorem staged : Runs (system xs) stageReceiver (beginAt h) () t ↔
    t = beginAt (stage h).h := by
  rw [stageReceiver,Runs.bind_iff]
  constructor
  · rintro ⟨ticket,_,first,second⟩
    obtain ⟨_,allocated,rfl⟩ := Flow.Linear.Port.runs.mp first
    rw [GeneratorInvocation.allocate,Flow.Linear.emit_effect] at allocated
    cases allocated
    obtain ⟨_,read,rfl⟩ := Flow.Linear.Port.runs.mp second
    change Flow.Linear.effect (GeneratorInvocation.lookup (stage h)) (stage h).h = _ at read
    rw [GeneratorInvocation.lookup_result] at read
    cases read
    rfl
  · rintro rfl
    exact ⟨stage h,beginAt (stage h).h,
      Flow.Linear.Port.runs.mpr ⟨_,by rw [GeneratorInvocation.allocate,Flow.Linear.emit_effect]; rfl,rfl⟩,
      Flow.Linear.Port.runs.mpr ⟨_,GeneratorInvocation.lookup_result h,rfl⟩⟩

def probeError : Objects.Completion Objects.ObjectId → Task (Objects.Completion V)
  | .throwValue x => includeCode memory (identityRead x)
  | _ => .blocked "the generator did not throw"

def resumeAndCheck : Task (Objects.Completion V) :=
  stageReceiver.bind fun _ =>
    (GeneratorNext.resume make .undef).bind probeError

theorem enter_iff :
    Flow.VM.Trace (system xs).expand (Flow.VM.start resumeAndCheck (beginAt h))
      (Flow.VM.start (.done (.normal (.object error.ctor))) (raisedAt (stage h).h)) ↔
      SyntaxError .generator xs .combined ∧ Enters xs h := by
  rw [Flow.VM.execution_iff,resumeAndCheck,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,setup,call⟩
    obtain rfl := staged.mp setup
    obtain ⟨_,_,body,observe⟩ := Runs.bind_iff.mp call
    obtain ⟨reason,rfl,rfl⟩ := escaped.mp body
    obtain ⟨store,lookup,eq⟩ := Flow.Linear.Port.runs.mp observe
    have same : (thrown (stage h).h).2 = store := congrArg GeneratorPause.State.store eq
    subst store
    exact ⟨reason,GeneratorEnter.accessed h calls,
      (GeneratorNext.resumed (fits xs) _).mp body,
      inspected.mp (AsyncMachine.relation.mpr (Flow.Linear.runs_iff.mpr lookup))⟩
  · rintro ⟨_,_,run,seen⟩
    exact ⟨(),_,staged.mpr rfl,Runs.bind_iff.mpr
      ⟨_,_,(GeneratorNext.resumed (fits xs) _).mpr run,
       Flow.Linear.Port.runs.mpr ⟨_,Flow.Linear.runs_iff.mp (AsyncMachine.relation.mp (inspected.mpr seen)),rfl⟩⟩⟩

end JsProof.JSCert.Registered.DynamicGoal
