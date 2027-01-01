import FlowLinearObserve
import FlowGeneratorMetaProbe
import Test262PromiseCallableInspect

/-!
A direct construction attempt follows the optional Reflect check. A
descriptor check reads the optional preliminary length, then transfers
control to the same heap inspector used by generator metadata clients.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseCallableComposition
open PromiseCallable
open GeneratorMeta (World)
open Objects (ObjectId)
open Flow.Linear (Code effect machine expansion fetch insist)
open Flow (Runs)

open GeneratorMeta (key Probe)
open Flow.Linear (observe)

def checks (i : ObjectId) : Test → List (World → Bool)
  | .nonConstructor own want =>
    [fun h : World => h.has i (key "prototype") == some own] ++
    (match want with
      | none => []
      | some b => [fun h : World => PromiseCallable.helper h i == some b]) ++
    [fun h : World => !(h.role i).constructible]
  | .descriptor none .. => []
  | other => [fun h : World => agrees h i other]

theorem checks_eq (i : ObjectId) (test : Test) (w : World) :
    (checks i test).all (· w) = agrees w i test := by
  cases test with
  | nonConstructor own expected =>
    change _ = PromiseCallable.ownPrototype w i own expected
    unfold PromiseCallable.ownPrototype
    cases expected with
    | none =>
      change (_ && (_ && true)) = _
      rw [Bool.and_true,Bool.and_true]
    | some b =>
      change (_ && (_ && (_ && true))) = _
      rw [Bool.and_true,Bool.and_assoc]
  | descriptor first k v writable enumerable configurable =>
    cases first with
    | none => rfl
    | some => exact Bool.and_true _
  | _ => exact Bool.and_true _

def probe (i : ObjectId) : Option (Objects.Key × Probe) → Code World Unit
  | none => .done ()
  | some (k,q) => (GeneratorMetaComposition.probe i k q).bind fun _ => .done ()

theorem probe_eq (i : ObjectId) (p : Option (Objects.Key × Probe)) (s : World) :
    effect (probe i p) s = (finish s i p).map (Prod.mk ()) := by
  cases p with
  | none => rfl
  | some r =>
    obtain ⟨k,q⟩ := r
    rw [probe,Flow.Linear.sequence,GeneratorMetaComposition.probe_eq,finish]
    cases q.run s i k <;> rfl

def conditions (f : File) (helper : Helpers) (i : ObjectId) : List (World → Bool) :=
  (fun _ => decide (helper = f.test.requires)) ::
    (fun s => decide (s.read f.origin.binding = some (.object i))) :: checks i f.test

def inspect (f : File) (helper : Helpers) (i : ObjectId) : Code World Unit :=
  observe (conditions f helper i) (probe i (requested f.test))

theorem conditions_eq (f : File) (helper : Helpers) (b : Found) :
    (conditions f helper b.id).all (· b.world) = f.checked helper b := by
  rw [conditions,List.all_cons,List.all_cons,checks_eq,File.checked,Bool.and_assoc]

theorem inspect_iff (f : File) (helper : Helpers) (b : Found) (t : World) :
    Runs machine (inspect f helper b.id) b.world () t ↔
      f.checked helper b = true ∧ Finished b.world b.id t (requested f.test) := by
  rw [inspect,Flow.Linear.observe_iff,conditions_eq,Flow.Linear.runs_iff,probe_eq,← finish_iff]
  cases finish b.world b.id (requested f.test) with
  | none => exact ⟨(fun h => by cases h.2),fun h => by cases h.2⟩
  | some u =>
    exact ⟨fun ⟨p,q⟩ => ⟨p,congrArg (fun v => some v.2) (Option.some.inj q)⟩,
      fun ⟨p,q⟩ => ⟨p,congrArg (Option.map (Prod.mk ())) q⟩⟩

end JsProof.Test262.PromiseCallableComposition
