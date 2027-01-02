import JModelModuleLogic
import JModelModuleDelivery
import Test262ModuleImportFailure

/-!
Every fulfilled initializer writes its own cell after the corresponding
resume job. On the first rejection no cell of the remaining suffix may
be initialized. The same allocated TypeError is tested for its brand,
inherited constructor and own message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImportAbort
open Test262 Test262.ModuleImportFailure Values
open Test262.ModuleImportReaction (Engine)
open Flow (Plan System Runs)
open ModuleStep (changeState)
open ModuleDelivery
open ErrorFamily (Family)
open GeneratorMeta (key)

variable {W Q R : Type} {sys : System (ModuleLive.Env × W) Q R}
  {jobs : System (Engine × W) Q R} {w : W} {msg : Text} {name : String} {s t : ModuleLive.Env}
  {items : List Item}

def Inspected (message : Text) : Prop :=
  realm.heap.node location = none ∧
  realm.invoke "TypeError" true (.given message) =
    some (address,(realm.build Family.typeError.proto (.given message)).2) ∧
  Objects.HasInstance.run ops (raised message) (.object Family.typeError.ctor) address =
    some (.normal true,raised message) ∧
  Objects.get inert (raised message) location (key "constructor") address 2 =
    some (.normal (.object Family.typeError.ctor),raised message) ∧
  Objects.get inert (raised message) location (key "message") address 1 =
    some (.normal (.primitive (.text message)),raised message)

theorem inspected_iff : Inspected msg ↔ ObservedError msg := by
  constructor
  · rintro ⟨fresh,allocated,brand,ctor,text⟩
    exact ⟨fresh,allocated,Objects.HasInstance.run_iff.mp brand,
      Objects.get_iff.mpr ctor,Objects.get_iff.mpr text⟩
  · intro h
    exact ⟨h.fresh,h.allocated,Objects.HasInstance.run_iff.mpr h.brand,
      Objects.get_iff.mp h.ctor,Objects.get_iff.mp h.text⟩

def init (owner x : String) (d : Datum) : Plan (ModuleLive.Env × W) Q R Unit :=
  changeState fun s => ModuleLive.initializeValue s ⟨owner,x⟩ (.scalar d)

theorem init_iff {x : String} {d : Datum} :
    Runs sys (init name x d) (s,w) () (t,w) ↔
      ModuleLive.initializeValue s ⟨name,x⟩ (.scalar d) = some t := by
  rw [init,ModuleStep.step]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

def Paused (jobs : System (Engine × W) Q R) (w : W) (o : Test262.Async.Outcome) : Prop :=
  ∃ q, Installed jobs w true .resume o q

theorem paused_iff {o : Test262.Async.Outcome} :
    Paused jobs w o ↔ ModuleImportFailure.waits o := by
  constructor
  · rintro ⟨q,run⟩; exact ⟨q,installed_iff.mp run⟩
  · rintro ⟨q,run⟩; exact ⟨q,installed_iff.mpr run⟩

def Walk (sys : System (ModuleLive.Env × W) Q R) (jobs : System (Engine × W) Q R)
    (w : W) (name : String) (msg : Text) : List Item → ModuleLive.Env → ModuleLive.Env → Prop
  | [],_,_ => False
  | ⟨x,.literal d⟩ :: rest,s,t =>
    Paused jobs w (.fulfilled (.scalar d)) ∧
    ∃ u, Runs sys (init name x d) (s,w) () (u,w) ∧ Walk sys jobs w name msg rest u t
  | ⟨_,.reject false _⟩ :: _,_,_ => False
  | ⟨x,.reject true m⟩ :: rest,s,t =>
    m = msg ∧ Inspected m ∧ Paused jobs w failed ∧
    (∃ q, Installed jobs w false .check failed q) ∧
    tdz name s (⟨x,.reject true m⟩ :: rest) = true ∧ t = s

theorem walk_iff : Walk sys jobs w name msg items s t ↔ Aborts name msg s items t := by
  constructor
  · induction items generalizing s with
    | nil => intro h; cases h
    | cons i rest ih =>
      obtain ⟨x,d⟩ := i
      cases d with
      | literal v =>
        rintro ⟨pause,u,write,more⟩
        exact .earlier (paused_iff.mp pause) (init_iff.mp write) (ih more)
      | reject bit m =>
        cases bit with
        | false => intro h; cases h
        | true =>
          rintro ⟨rfl,error,pause,⟨q,installed⟩,pendingCheck,rfl⟩
          exact .first (inspected_iff.mp error) (paused_iff.mp pause)
            ⟨q,installed_iff.mp installed⟩ (pending pendingCheck)
  · intro h
    induction h with
    | earlier pause write _ tail =>
      exact ⟨paused_iff.mpr pause,_,init_iff.mpr write,tail⟩
    | first error pause reported waiting =>
      obtain ⟨q,installed⟩ := reported
      exact ⟨rfl,inspected_iff.mpr error,paused_iff.mpr pause,⟨q,installed_iff.mpr installed⟩,
        ModuleLogic.every (fun i h => decide_eq_true (waiting i h)),rfl⟩

theorem stopped (h : Walk sys jobs w name msg items s t) :
    ∃ before x after, items = before ++ ⟨x,.reject true msg⟩ :: after ∧
      (∀ i ∈ before, ∃ d, i.input = .literal d) ∧ Pending name t (⟨x,.reject true msg⟩ :: after) :=
  (walk_iff.mp h).suffix

theorem unique {msg' : Text} {u : ModuleLive.Env} (h : Walk sys jobs w name msg items s t)
    (other : Walk sys jobs w name msg' items s u) : msg = msg' ∧ t = u :=
  (walk_iff.mp h).unique (walk_iff.mp other)

end JsProof.JSCert.Registered.ImportAbort
