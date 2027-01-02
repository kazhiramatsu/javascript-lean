import JModelIteratorOriginText
import FlowClassGeneratorTransfer

/-!
String and RegExp generator construction share one interface over a heap with RegExp scope. The latter branch performs cloning and lastIndex transfer before allocating its private generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorOrigin
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)

open StringFlags (Realm)
open RegExpContext.ContextFlow (heapCell)
open RegExpIterator (clone cloned)
open RegExpIterator.CloneFlow (generate_iff)

def initial : Source → Realm
  | .regexp _ => RegExpIterator.initial
  | _ => ⟨StringIteration.initial,{}⟩

def ready (x : Source) : Realm :=
  ⟨x.heap,match x with
    | .regexp _ => (RegExpIterator.matcher false).2.scope
    | _ => {}⟩

def launch : Source → Code Realm ObjectId
  | .string s => heapCell.embed (generate (text s))
  | .boxed => heapCell.embed wrapped
  | .regexp s =>
    (RegExpIterator.CloneFlow.generate .dot s false).bind fun (_,i) => .done i

def start (x : Source) : Code Realm ObjectId :=
  insist (Strings.allowed x.input) (launch x)

theorem started {x : Source} (ok : Started x) : Ends (start x) (initial x) x.id (ready x) := by
  rw [start,AsyncMachine.checked]
  refine ⟨started_iff.mp ok,?_⟩
  cases x with
  | string s => exact (AsyncMachine.frame heapCell).mpr ⟨_,string_started ok,rfl⟩
  | boxed => exact (AsyncMachine.frame heapCell).mpr ⟨_,box_started ok,rfl⟩
  | regexp s =>
    have valid := Strings.allowed_iff.mp (started_iff.mp ok)
    have copy := cloned .dot (s := s) valid false
    rw [launch,AsyncMachine.bind]
    refine ⟨(clone .dot s false,RegExpWord.generatorId),RegExpIterator.CloneFlow.launched false,?_,?_⟩
    · exact relation.mpr (generate_iff.mpr ⟨copy,rfl,rfl,rfl⟩)
    · exact relation.mpr .done

theorem start_iff {x : Source} {i : ObjectId} {t : Realm} :
    Ends (start x) (initial x) i t ↔ Started x ∧ i = x.id ∧ t = ready x := by
  constructor
  · intro ran
    have ok := started_iff.mpr (AsyncMachine.checked.mp ran).1
    exact ⟨ok,AsyncMachine.unique ran (started ok)⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact started ok

theorem stored {x : Source} {i : ObjectId} {t : Realm} (ran : Ends (start x) (initial x) i t) :
    x.world.node i = none ∧ t.heap.node i = some (proto x.kind.owner) ∧
      IteratorObjects.accepts i (.object i) = true ∧
      IteratorObjects.accepts i (.object x.kind.owner) = false := by
  obtain ⟨ok,rfl,rfl⟩ := start_iff.mp ran
  exact ⟨ok.fresh,ok.stored,ok.identity,ok.owner_unbranded⟩

variable {A : Type}

def client (x : Source) (k : ObjectId → Code World A) : Code Realm A :=
  (start x).bind fun id => heapCell.embed (k id)

theorem client_iff {x : Source} {k : ObjectId → Code World A} {a : A} {t : Realm} :
    Ends (client x k) (initial x) a t ↔
      Started x ∧ Ends (k x.id) x.heap a t.heap ∧ t.scope = (ready x).scope := by
  rw [client,AsyncMachine.bind]
  constructor
  · rintro ⟨i,u,first,tail⟩
    obtain ⟨ok,rfl,rfl⟩ := start_iff.mp first
    obtain ⟨z,ran,rfl⟩ := (AsyncMachine.frame heapCell).mp tail
    exact ⟨ok,ran,rfl⟩
  · rintro ⟨ok,ran,scope⟩
    refine ⟨_,_,started ok,(AsyncMachine.frame heapCell).mpr ⟨t.heap,ran,?_⟩⟩
    exact congrArg (StringFlags.Realm.mk t.heap) scope.symm

end JsProof.JSCert.Registered.IteratorOrigin
