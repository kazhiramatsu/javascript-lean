import FlowClassBorrowRead

/-! Direct calls check the actual method and the receiver's own
    private slot. The operand list is evaluated before the brand
    check. Extra arguments do not alter the result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.BoxedMethod.MethodFlow
open Objects BoxedBrand
open Values (Datum Number)
open Flow.Linear (effect sequence fetch insist emit machine isolate)
open Flow (Runs)
open PrimitiveHome (key)

def home (d : Direct) : Code Unit :=
  match d.receiver with
  | none => .done ()
  | some r => allocate r .posZero

theorem home_effect (d) : effect (home d) initial = some ((),d.home) := by
  rw [home,Direct.home]
  cases d.receiver <;> rfl

def invokeDirect (m : Method) (base : ObjectId) (_args : List Objects.Value) : Code Output :=
  .read fun h =>
  match unbox m.family h.extra.slots (.object base) with
  | none => .done .typeError
  | some d => .done (.normal (.primitive (m.result d)))

theorem invoke_effect (m base xs h) :
    effect (invokeDirect m base xs) h = some (invoke m h.extra.slots (.object base) xs,h) := by
  rw [invokeDirect,effect,invoke]
  cases unbox m.family h.extra.slots (.object base) <;> rfl

def confirm (d : Direct) : Code World :=
  (args d.args).bind fun xs =>
  (invokeDirect d.method d.base xs).bind fun out =>
  insist (decide (out = .normal (.primitive d.expected))) <|
    .read fun h => .done h

theorem confirms {d s t u} :
    Runs machine (confirm d) s u t ↔
      invoke d.method s.extra.slots (.object d.base) d.argsOf = .normal (.primitive d.expected) ∧
      u = s ∧ s = t := by
  rw [Flow.Linear.runs_iff,confirm,sequence,args_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,invoke_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,Flow.Linear.insisting,decide_eq_true_eq,Flow.Runs.read_iff,
    Flow.Runs.done_iff]
  exact and_congr Iff.rfl (and_congr eq_comm Iff.rfl)

def direct (call : Calls State) (d : Direct) : Code World :=
  (home d).bind fun _ =>
  (read call d.base d.method.name d.method.id 2).bind fun _ =>
  confirm d

theorem direct_iff {d : Direct} :
    (∀ call, Runs machine (direct call d) initial d.home d.home) ↔ Returned d := by
  have start : ∀ call, Runs machine (direct call d) initial d.home d.home ↔
      Get call d.home d.base (key d.method.name) (.object d.base) 2
        (.normal (.object d.method.id),d.home) ∧
      invoke d.method d.home.extra.slots (.object d.base) d.argsOf =
        .normal (.primitive d.expected) := by
    intro call
    rw [Flow.Linear.runs_iff,direct,sequence,home_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [← Flow.Linear.runs_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,s,got,done⟩
      obtain ⟨ok,_,rfl⟩ := confirms.mp done
      exact ⟨read_iff.mp got,ok⟩
    · intro h
      exact ⟨(),d.home,read_iff.mpr h.1,confirms.mpr ⟨h.2,rfl,rfl⟩⟩
  constructor
  · intro ran
    have ok := ((start quiet).mp (ran quiet)).2
    refine ⟨linked _,fun call => ((start call).mp (ran call)).1,?_,fun _ => ok⟩
    rw [invoke] at ok
    cases hit : unbox d.method.family d.home.extra.slots (.object d.base) with
    | none => rw [hit] at ok; cases ok
    | some v =>
      rw [hit] at ok
      exact ⟨v,unbox_iff.mp hit,Objects.Value.primitive.inj (Objects.Completion.normal.inj ok)⟩
  · exact fun yes call => (start call).mpr ⟨yes.read call,yes.success _⟩

end JsProof.Test262.BoxedMethod.MethodFlow
