import JModelIteratorOriginLookup
import FlowClassStringTrimBoxInput
import FlowClassStringConvert

/-!
String iteration resolves the iterator method, rejects nullish receivers and coerces the actual receiver before storing the private generator identity. Object construction precedes all three steps for the boxed case.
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

open StringCalls.ArgumentFlow (methods models)
open StringScripts.StringFlow (allocate)
open Strings.Iteration (Cursor)

def openCursor (v : V) : Code World (Objects.Completion Cursor) :=
  if Strings.nullish v then .done .typeError
  else (Flow.PatternActions.text methods StringCalls.ops v).bind fun out =>
    .done (out.map Cursor.ready)

theorem openCursor_eq (v : V) (h : World) :
    effect (openCursor v) h = Strings.Iteration.create StringCalls.ops h v := by
  rw [openCursor,Strings.Iteration.create]
  cases Strings.nullish v with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide),sequence,
      Flow.Linear.effect_of_implements (Flow.PatternActions.text_iff (ops := StringCalls.ops) models v)]
    cases Strings.toText StringCalls.ops h v <;> rfl

theorem openCursor_iff {v : V} {h t : World} {r : Objects.Completion Cursor} :
    Ends (openCursor v) h r t ↔ Strings.Iteration.Creates StringCalls.ops h v (r,t) := by
  rw [relation,Flow.Linear.runs_iff,openCursor_eq,Strings.Iteration.creates_iff]

def generate (v : V) : Code World ObjectId :=
  (lookup v).bind fun _ =>
    Flow.ObjectEffect.normal (openCursor v) fun _ =>
      allocate (proto StringIteration.prototype)

theorem generated {v : V} {h u : World} {s : Text}
    (found : IteratorLookup.Found h v u)
    (made : Strings.Iteration.Creates StringCalls.ops u v (.normal (.ready s),u)) :
    Ends (generate v) h (u.allocate (proto StringIteration.prototype)).1
      (u.allocate (proto StringIteration.prototype)).2 := by
  rw [generate,AsyncMachine.bind]
  refine ⟨(),u,lookup_iff.mpr found,?_⟩
  rw [relation,Flow.ObjectEffect.normal_iff]
  exact ⟨_,u,relation.mp (openCursor_iff.mpr made),Flow.Linear.runs_iff.mpr rfl⟩

def wrapped : Code World ObjectId :=
  (StringTrimBox.BoxFlow.create ⟨true,.missing⟩).bind generate

theorem string_started {s : Text} (started : Started (.string s)) :
    Ends (generate (text s)) StringIteration.initial (.string s : Source).id
      (.string s : Source).heap := by
  cases started.prepared with
  | string found made => exact generated found made

theorem box_started (started : Started .boxed) :
    Ends wrapped StringIteration.initial Source.boxed.id Source.boxed.heap := by
  cases started.prepared with
  | boxed made found ready =>
    exact AsyncMachine.bind.mpr ⟨_,_,relation.mpr (StringTrimBox.BoxFlow.create_iff.mpr made),
      generated found ready⟩

end JsProof.JSCert.Registered.IteratorOrigin
