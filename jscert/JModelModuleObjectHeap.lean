import FlowLinear
import Test262ModuleObjectClasses

/-!
Follow each absent trap through its actual handler heap. For class
clients retain both the surrounding assignment and field definition,
or the original private receiver captured before inner allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleObjectHeap
open Test262 Test262.ModuleObject Objects Values
open Flow.Linear (Code effect fetch insist lookup test machine runs_iff)
open Flow (Runs)

variable {S : Type}

def forward (call : Calls S) (owner : String) : List ObjectId → Code (Heap S) Bool
  | [] => .done (ModuleNamespace.preventExtensions owner)
  | i :: rest => .read fun h =>
    fetch (get call h i Forward.trap (.object i) h.nodes.length) fun
      | (.normal value,next) => .write next (insist (Forward.missing value) (forward call owner rest))
      | _ => .blocked "abrupt proxy trap read"

theorem forward_effect (call : Calls S) (owner : String) (ids : List ObjectId) (h : Heap S) :
    effect (forward call owner ids) h = Forward.walk call owner ids h := by
  induction ids generalizing h with
  | nil => rfl
  | cons i rest ih =>
    rw [forward,effect,Flow.Linear.lookup,Forward.walk]
    cases get call h i Forward.trap (.object i) h.nodes.length with
    | none => rfl
    | some result =>
      obtain ⟨reply,next⟩ := result
      cases reply with
      | normal value =>
        change effect (.write next (insist (Forward.missing value) (forward call owner rest))) h = _
        rw [effect,test,ih]
        rfl
      | _ => rfl

theorem forward_iff {call : Calls S} {owner : String} {ids : List ObjectId} {h t : Heap S} {b : Bool} :
    Runs machine (forward call owner ids) h b t ↔ Forward.Delegates call owner ids h (b,t) := by
  rw [runs_iff,forward_effect]
  exact ⟨Forward.sound,Forward.Delegates.run⟩

abbrev Static := Heap (Option Objects.Value)

def publish (call : Calls (Option Objects.Value)) : Code Static Unit :=
  .read fun before =>
    fetch (ClassDefinition.install before 0 DefaultClass.name DefaultClass.property) fun
      | (.normal (.object id),named) => .write named (.read fun h =>
        fetch (get call h id DefaultClass.name (.object id) 1) fun
          | (.normal x,t) => .write {t with extra := some x} (.read fun store =>
            fetch (ClassDefinition.install store id DefaultClass.field (.data x true true true)) fun
              | (.normal _,u) => .write u (.done ())
              | _ => .blocked "field definition failed")
          | _ => .blocked "static initializer failed")
      | _ => .blocked "anonymous class name installation failed"

theorem publish_effect (call : Calls (Option Objects.Value)) :
    effect (publish call) DefaultClass.initial = some ((),DefaultClass.completed) := by
  rw [publish,effect,Flow.Linear.lookup,ClassDefinition.install_iff.mpr DefaultClass.named_first]
  change effect (.write DefaultClass.named _) DefaultClass.initial = _
  rw [effect,effect,Flow.Linear.lookup,get_iff.mp (DefaultClass.initializer call)]
  change effect (.write DefaultClass.assigned _) DefaultClass.named = _
  rw [effect,effect,Flow.Linear.lookup,show ClassDefinition.install DefaultClass.assigned 0 DefaultClass.field
    (.data DefaultClass.value true true true) = _ from ClassDefinition.install_iff.mpr DefaultClass.installed]
  rfl

theorem published {call : Calls (Option Objects.Value)} {h : Static} :
    Runs machine (publish call) DefaultClass.initial () h ↔ DefaultClass.run call = some h := by
  rw [runs_iff,publish_effect,DefaultClass.ran]
  constructor <;> intro eq <;> cases eq <;> rfl

def nested (label : String) (value : Datum) : Code Classes.Store (Objects.Completion Datum) :=
  .read fun h =>
    match Classes.install h (Capture.address label) (.field value) with
    | (.normal _,initialized) => .write initialized (.read fun outer =>
      fetch (get Capture.noCalls outer 3 (GeneratorMeta.key "f") (.object 3) 2) fun
        | (.normal (.object 2),t) =>
          let closure := Capture.capture 3 label
          .write (Capture.inner t) (.read fun inner =>
            fetch (get Capture.noCalls inner 7 (GeneratorMeta.key "g") (.object 7) 2) fun
              | (.normal (.object 6),u) => .write u
                (.action (fun last => Capture.invoke last closure 7) "private read failed")
              | _ => .blocked "missing inner method")
        | _ => .blocked "missing outer method")
    | _ => .blocked "private field installation failed"

theorem nested_effect (label : String) (value : Datum) :
    effect (nested label value) Capture.outer =
      some (.normal value,Capture.inner (Capture.initialized label value)) := by
  rw [nested,effect,Capture.install]
  dsimp only
  rw [effect,effect,Flow.Linear.lookup,get_iff.mp (Capture.lookup_outer label value)]
  dsimp only [Bind.bind,Option.bind]
  change effect (.write (Capture.inner (Capture.initialized label value)) _) _ = _
  rw [effect,effect,Flow.Linear.lookup,get_iff.mp (Capture.lookup_inner label value)]
  dsimp only [Bind.bind,Option.bind]
  change effect (.write (Capture.inner (Capture.initialized label value)) _) _ = _
  rw [effect,Flow.Linear.action]
  exact Capture.closes_over label value 7

theorem nested_iff {label : String} {value : Datum} {h : Classes.Store} {answer : Objects.Completion Datum} :
    Runs machine (nested label value) Capture.outer answer h ↔
      Capture.run label value = some (answer,h) := by
  rw [runs_iff,nested_effect,Capture.ran]

end JsProof.JSCert.Registered.ModuleObjectHeap
