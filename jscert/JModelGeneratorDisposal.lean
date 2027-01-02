import JModelGeneratorSubscription

/-!
Consume the saved entry, then either send the completed iterator
result immediately or subscribe the disposal reaction. The callback
type determines which value the awaiting branch receives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorRelease
open Test262 AsyncDelivery GeneratorResource
open ModuleResource (Mode)
open Flow.Linear (Code effect fetch insist)

def release (m : Mode) (v : Bool) : Code Actor Unit :=
  .read fun s =>
  match m.kind with
  | .sync =>
    fetch (leave m v s.fr) fun released =>
    .write {s with fr:=released} <| .read fun u => commit (u.send true)
  | .async =>
    .write s.alloc <|
    fetch (leave m v s.alloc.fr) fun released =>
    .write {s.alloc with fr:=released} <|
    match Objects.Resources.reply (m = .adapted) (route m) with
    | .awaitValue (.ok answer) =>
      insist (decide (answer = if m = .adapted then .undef else .object privatePromise)) <|
      .read fun u =>
      AsyncDelivery.proceed (u.settle s.fresh undefined) fun t =>
      commit (t.listen s.fresh .disposed)
    | _ => .blocked "missing await"

theorem release_eq (m : Mode) (v : Bool) (s : Actor) :
    effect (release m v) s = (close m v s).map (Prod.mk ()) := by
  cases m with
  | sync =>
    rw [release,close,effect]
    dsimp only [Mode.kind]
    rw [Flow.Linear.lookup]
    apply chain
    intro f
    rw [effect,effect,committed]
  | direct | adapted =>
    rw [release,close,effect]
    dsimp only [Mode.kind]
    rw [effect,Flow.Linear.lookup]
    apply chain
    intro f
    rw [effect]
    let a : Actor := {s.alloc with fr:=f}
    change effect (AsyncDelivery.proceed (a.settle s.fresh undefined) fun t =>
      commit (t.listen s.fresh .disposed)) a =
      ((a.settle s.fresh undefined).bind (fun t => t.listen s.fresh .disposed)).map (Prod.mk ())
    rw [through]
    apply chain
    intro t
    exact committed _ _

def react (m : Mode) (v : Bool) (job : Job) : Code Actor Unit :=
  match job with
  | (.yielded,.fulfilled (.scalar .undef)) =>
    .read fun s => fetch (suspend .suspendYield s.fr) fun fr =>
    .write {s with fr} <| .read fun t => commit (t.send false)
  | (.first id,r) => insist (decide (r = (answer false).result id)) second
  | (.released,.fulfilled (.scalar .undef)) => release m v
  | (.disposed,.fulfilled (.scalar .undef)) =>
    .read fun s => commit (resumedExit s)
  | (.last id,r) =>
    insist (decide (r = (answer true).result id)) <|
    .read fun s => AsyncDelivery.proceed s.mark fun t => commit (t.settle mainId undefined)
  | (.report unused,.fulfilled (.scalar .undef)) =>
    .read fun s => .write {s with reports:=s.reports ++ [[]]} <|
    .read fun t => commit (t.settle unused undefined)
  | _ => .blocked "unexpected resource reaction"

theorem reacted (m : Mode) (v : Bool) (job : Job) (s : Actor) :
    effect (react m v job) s = (fire m v s job).map (Prod.mk ()) := by
  have guard_eq (p : Prop) [Decidable p] : (guard (decide p) : Option Unit) = guard p := by
    by_cases hp : p <;> simp only [guard,hp,decide_true,decide_false,ite_true,
      Bool.false_eq_true,ite_false]
  obtain ⟨task,arg⟩ := job
  cases task with
  | first i =>
    dsimp only [react,fire]
    rw [Flow.Linear.test,guard_eq]
    apply chain
    intro
    exact second_eq s
  | last i =>
    dsimp only [react,fire]
    rw [Flow.Linear.test,guard_eq]
    apply chain
    intro
    rw [effect,through]
    apply chain
    intro
    exact committed _ _
  | yielded | released | disposed | report =>
    cases arg with
    | rejected => rfl
    | fulfilled x =>
      cases x with
      | object | promise | testError => rfl
      | scalar val =>
        cases val <;> first | rfl | skip
        dsimp only [react,fire]
        first
        | exact release_eq m v s
        | exact committed (resumedExit s) s
        | rw [effect,effect,effect,committed]; rfl
        | rw [effect,Flow.Linear.lookup]
          apply chain
          intro f
          rw [effect,effect,committed]

end JsProof.JSCert.Registered.GeneratorRelease
