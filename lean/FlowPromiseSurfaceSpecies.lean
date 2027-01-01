import FlowPromiseSurfaceLookup
import FlowGeneratorMetaWrite
import Test262PromiseSurfaceProbe

/-! A rejected assignment to the getter-only @@species accessor does
not skip the second getter. The deletion probe starts only after both
reads and the intervening ordinary assignment have returned normally. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseSurfaceComposition
open PromiseSurface
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)
open GeneratorMeta (trialValue deleteCheck)

def write (v : V) := Flow.OrdinaryAccess.set fire ctor speciesKey v (.object ctor) 1

theorem write_eq (v : V) (h : Store) :
    effect (write v) h = Objects.set access h ctor speciesKey v (.object ctor) 1 :=
  effect_of_implements (Flow.OrdinaryAccess.set_iff dispatches ctor speciesKey v (.object ctor) 1) h

def verify (v : V) : Code Store Unit :=
  (read ctor speciesKey 1).bind fun
    | .normal actual => insist (!Properties.same actual v) (.done ())
    | _ => .blocked "read after assignment"

def assign (v : V) : Code Store Unit :=
  (write v).bind fun
    | .normal _ => verify v
    | _ => .blocked "normal write probe required"

def rejected : Code Store Unit :=
  (read ctor speciesKey 1).bind fun
    | .normal old => fetch (trialValue old) assign
    | _ => .blocked "species getter"

theorem rejected_eq (h : Store) : store rejected h = forbidden h := by
  rw [rejected,store_bind,read_eq,forbidden]
  rcases Objects.get access h ctor speciesKey (.object ctor) 1 with _|⟨r,t⟩
  · rfl
  cases r with
  | normal old =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_fetch]
    cases trialValue old with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [assign,store_bind,write_eq]
      rcases Objects.set access t ctor speciesKey v (.object ctor) 1 with _|⟨r,u⟩
      · rfl
      cases r with
      | normal =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [verify,store_bind,read_eq]
        rcases Objects.get access u ctor speciesKey (.object ctor) 1 with _|⟨r,z⟩
        · rfl
        cases r with
        | normal actual =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          cases Properties.same actual v <;> rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

def inWorld (s : World) (op : Code World Unit) : Code Store Unit :=
  .read fun h => (isolate {s with heap := h} op).bind fun pair => .write pair.2.heap (.done ())

theorem projected (s : World) (op : Code World Unit) (h : Store) (r : Option Store)
    (law : ∀ w : World, w.heap = h → effect op w = r.map (GeneratorMetaComposition.replaceHeap w)) :
    store (inWorld s op) h = r := by
  rw [inWorld,store_read,store_bind,isolate_eq,law _ rfl]
  cases r <;> rfl

def erase (s : World) (i : ObjectId) (k : Key) : Code Store Unit :=
  inWorld s (GeneratorMetaComposition.erase i k true)

theorem erase_eq (s : World) (i : ObjectId) (k : Key) (h : Store) :
    store (erase s i k) h = deleteCheck h i k true := by
  apply projected
  intro w eq
  rw [GeneratorMetaComposition.erase_eq,eq]

def removeGetter (s : World) (probe : Bool) : Code Store Unit :=
  .read fun h => fetch (h.node ctor) fun o => fetch (o.own speciesKey) fun d =>
    insist (decide (d = speciesDescriptor)) <|
      (if probe then rejected else .done () : Code Store Unit).bind fun _ =>
        erase s ctor speciesKey

theorem getter_eq (s : World) (probe : Bool) (h : Store) :
    store (removeGetter s probe) h = species h probe := by
  rw [removeGetter,store_read,store_fetch,species]
  cases h.node ctor with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_fetch]
    cases o.own speciesKey with
    | none => rfl
    | some d =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases (decide (d = speciesDescriptor)) with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,store_then]
        cases probe with
        | false => exact erase_eq ..
        | true =>
          rw [ite_eq_left rfl,rejected_eq]
          cases forbidden h with
          | none => rfl
          | some t => exact erase_eq ..

end JsProof.Test262.PromiseSurfaceComposition
