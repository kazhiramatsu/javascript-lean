import FlowClassSortMutation

/-! Closures record the call first, execute all mutations, then return
    or raise. A throwing setter never performs the implicit field update. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SortScripts.SortFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect)
open EditScripts.EditFlow (writeAt write_effect)

def changes := Flow.Series.compile mutation

theorem changes_effect (items h) :
    effect (changes items) h = (mutate h items).map receipt :=
  Flow.Linear.Commands.series (run := fun s m => Mutation.apply s m) (walk := mutate)
    mutated (fun _ => rfl) (fun _ _ _ => rfl) h items

def getterBody (i : ObjectId) (items : List Mutation) (result : Return) : ResultCode V :=
  (changes items).bind fun _ =>
    match result with
    | .field => SearchEffects.HookFlow.load i field
    | .value x => (term x).bind fun v => .done (.normal v)
    | .fail kind => SearchEffects.HookFlow.raise kind

theorem getter_body (i items result h) :
    effect (getterBody i items result) h = readClosure h i items result := by
  rw [getterBody.eq_def,readClosure.eq_def]
  apply Flow.Linear.Gate.changed (changes_effect items h)
  intro t
  cases result with
  | field => exact SearchEffects.HookFlow.load_effect i field t
  | value x =>
    apply receiving (term_effect x t)
    intros
    rfl
  | fail => rfl

def setterBody (i : ObjectId) (v : V) (items : List Mutation) (failure : Option Fault) :
    ResultCode Unit :=
  (changes items).bind fun _ =>
    match failure with
    | some kind => SearchEffects.HookFlow.raise kind
    | none => (putData i field v).bind fun _ => .done (.normal ())

theorem setter_body (i v items failure h) :
    effect (setterBody i v items failure) h = writeClosure h i v items failure := by
  rw [setterBody.eq_def,writeClosure.eq_def]
  apply Flow.Linear.Gate.changed (changes_effect items h)
  intro t
  cases failure with
  | some => rfl
  | none =>
    apply Flow.Linear.Gate.changed (wrote i field v t)
    intro _
    rfl

def getter (env : Context) (i id : ObjectId) : ResultCode V :=
  fetch (resolve env id) fun
  | .getter items ret => .read fun h =>
    .write (SearchEffects.note h id (.object i)) (getterBody i items ret)
  | _ => .blocked "unavailable getter"

def setter (env : Context) (i id : ObjectId) (v : V) : ResultCode Unit :=
  fetch (resolve env id) fun
  | .setter items failure => .read fun h =>
    .write (SearchEffects.note h id (.object i)) (setterBody i v items failure)
  | _ => .blocked "unavailable setter"

theorem getter_effect (env i id h) :
    effect (getter env i id) h = SortScripts.getter env h i id := by
  rw [getter,SortScripts.getter]
  apply Reads.visit
  intro body
  cases body with
  | getter items ret => exact getter_body i items ret _
  | _ => rfl

theorem setter_effect (env i id v h) :
    effect (setter env i id v) h = SortScripts.setter env h i id v := by
  rw [setter,SortScripts.setter]
  apply Reads.visit
  intro body
  cases body with
  | setter items failure => exact setter_body i v items failure _
  | _ => rfl

theorem setter_throws {env i id v items fault h t out u}
    (body : resolve env id = some (.setter items (some fault)))
    (seen : Runs machine (changes items) (SearchEffects.note h id (.object i)) () t) :
    Runs machine (setter env i id v) h out u ↔ SearchEffects.raised t fault = (out,u) := by
  have done := (Flow.Linear.Commands.exact_run (changes_effect items _)).mp seen
  rw [Flow.Linear.runs_iff,setter_effect,SortScripts.setter,body]
  change writeClosure (SearchEffects.note h id (.object i)) i v items (some fault) = some (out,u) ↔ _
  rw [writeClosure,done]
  exact ⟨fun eq => Option.some.inj eq,fun eq => congrArg some eq⟩

end JsProof.Test262.SortScripts.SortFlow
