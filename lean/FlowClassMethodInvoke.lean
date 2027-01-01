import FlowClassMethodSetup

/-! The function call and the inherited getter have separate lookup
    paths. Both receive the original receiver. The state returned by
    the function call is the state in which the getter is resolved. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

def getter (site : CallSite) : Dispatcher := fun id self args =>
  if site.getter = some id ∧ args = [] then .done (.normal self)
  else .done .typeError

theorem getter_iff (site : CallSite) :
    Flow.OrdinaryAccess.Dispatches machine (getter site) site.hooks.calls := by
  intro id self args s out t
  rw [Flow.Linear.runs_iff]
  unfold getter CallSite.hooks
  dsimp only
  by_cases ok : site.getter = some id ∧ args = []
  · rw [ite_eq_left ok,ite_eq_left ok]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

def dispatch (site : CallSite) (fn self : V) : Code Answer :=
  insist (decide (fn = .object site.method)) <|
    .read fun h =>
      insist (decide (h.node site.method = some (ObjectBox.functionObject 0))) <|
        .done (.normal self)

theorem dispatch_iff (site fn self) :
    Implements machine (dispatch site fn self) (fun h => site.invoke h fn self) := by
  intro h out t
  rw [Flow.Linear.runs_iff]
  unfold dispatch CallSite.invoke
  dsimp only
  cases decide (fn = .object site.method)
  · rfl
  change effect (.read _) h = _ ↔ _
  rw [effect]
  cases decide (h.node site.method = some (ObjectBox.functionObject 0)) <;> rfl

def call (site : CallSite) (n : Name) : Code Answer :=
  Flow.OrdinarySuper.call site.hooks (getter site) site.scope.home
    (.done (.normal (.object site.scope.self))) (.done (.normal (.primitive (.text n.text))))
    (dispatch site)

theorem call_effect (site n h) :
    effect (call site n) h =
      Objects.SuperRef.call site.hooks site.scope.home site.scope.receiver n.index site.invoke h :=
  effect_of_implements (Flow.OrdinarySuper.call_iff site.scope.home (getter_iff site)
    (Flow.Effect.Implements.done _) (Flow.Effect.Implements.done _) (dispatch_iff site)) h

def assertReceiver (site : CallSite) (next : Code Unit) : Answer → Code Unit
  | .normal x => insist (decide (x = .object site.scope.self)) next
  | _ => .blocked "super access failed"

def accessor (site : CallSite) : Option Name → Code Unit
  | none => .done ()
  | some n =>
    (read site.hooks (getter site) site.scope n).bind (assertReceiver site (.done ()))

theorem accessor_effect (site field h) :
    effect (accessor site field) h = (site.accessor h field).map (fun t => ((),t)) := by
  cases field with
  | none => rfl
  | some field =>
    rw [accessor,sequence,read_effect (getter_iff site),CallSite.accessor]
    dsimp only
    cases Objects.SuperRef.evaluate site.hooks site.scope.home site.scope.receiver field.index h with
    | none => rfl
    | some r =>
      rcases r with ⟨out,t⟩
      cases out with
      | normal x =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,assertReceiver]
        cases decide (x = .object site.scope.self) <;> rfl
      | _ => rfl

def runSite (site : CallSite) (method : Name) (field : Option Name) : Code Unit :=
  (call site method).bind (assertReceiver site (accessor site field))

theorem site_effect (site method field) :
    effect (runSite site method field) site.heap =
      (site.run method field).map (fun t => ((),t)) := by
  unfold runSite CallSite.run
  rw [sequence,call_effect]
  dsimp only
  cases Objects.SuperRef.call site.hooks site.scope.home site.scope.receiver method.index
      site.invoke site.heap with
  | none => rfl
  | some r =>
    rcases r with ⟨out,t⟩
    cases out with
    | normal x =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,assertReceiver]
      cases decide (x = .object site.scope.self)
      · rfl
      exact accessor_effect site field t
    | _ => rfl

end JsProof.Test262.SuperMethod.MethodFlow
