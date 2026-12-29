import Test262ArrayLocaleResizeCheck
import Test262TypedLocaleResizeFlow

/-!
The complete ordinary loop, with an independent assertion at each call.
Use the same packet, mutation engine and ordered constructor roster as the
typed-array flow. Observations are of the ordinary Array method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedLocaleResize (Cell Expected Hook Command)
open Resizable (Block)
open ArrayJoin (Picks render)
open TypedLocaleResize (Locale Agrees Plan frame value advance small written plain result
  checkCells expected ExpectedResult get_at text_at joined)
open IteratorResizeCallback (emitted)

open IteratorResizeEdit (Packet pack unpackCells transfer)
open IteratorStable (empty_image Changed)
open TypedLocaleResize (direct observes initial)

def traceOK (v : Views) (s : Packet) : List Command → Bool
  | [] => true
  | .mutate m::cs => m.valid (unpackCells s) && traceOK v (pack (m.apply (unpackCells s))) cs
  | .invoke x want::cs => check (direct v s x) want && traceOK v s cs

def ordinary (s : Setup) (cs : List Command) :=
  s.valid && cs.any observes && traceOK s.views (initial s) cs

inductive Steps (v : Views) (locale : Locale) (args : List V) (e : Element) (le : Bool) :
    Packet → Block → List Command → Prop where
  | done : Image e le (unpackCells s) b → Steps v locale args e le s b []
  | update : Changed e le (unpackCells s) b m last →
      Steps v locale args e le (pack (m.apply (unpackCells s))) last cs →
      Steps v locale args e le s b (.mutate m::cs)
  | assert : Observed (direct v s x) e le b locale args want →
      Steps v locale args e le s b cs →
      Steps v locale args e le s b (.invoke x want::cs)

variable {s : Packet} {e : Element} {le : Bool} {b : Block}
  {v : Views} {cs : List Command} {locale : Locale}

theorem trace (image : Image e le (unpackCells s) b) (agrees : Agrees locale)
    (ok : traceOK v s cs = true) (args : List V) :
    Steps v locale args e le s b cs := by
  induction cs generalizing s b with
  | nil => exact .done image
  | cons c cs ih =>
    cases c with
    | mutate m =>
      rw [traceOK,Bool.and_eq_true] at ok
      obtain ⟨_,change,stored⟩ := IteratorStable.change image ok.1
      exact .update change (ih (transfer stored) ok.2)
    | invoke x out =>
      rw [traceOK,Bool.and_eq_true] at ok
      exact .assert (run (p:=direct v s x) image (Nat.zero_le _) agrees ok.1 args) (ih image ok.2)

def Complete (s : Setup) (cs : List Command) (locale : Locale) (args : List V)
    (le : Bool) (e : Element) :=
  (∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)) ∧
  Steps s.views locale args e le (initial s) (extent e s.initial DataViews.zeros) cs

structure Ordinary (s : Setup) (cs : List Command) (locale : Locale) (args : List V) : Prop where
  setup : s.Ready
  observed : cs.any observes = true
  loop : ∀ le enabled, TypedArrayFamily.Visits (Complete s cs locale args le) (ForOf.Resize.constructors enabled)

theorem regular {setup : Setup} (ok : ordinary setup cs = true) (agrees : Agrees locale)
    (args : List V) : Ordinary setup cs locale args := by
  rw [ordinary,Bool.and_eq_true,Bool.and_eq_true] at ok
  have ready := Setup.ready ok.1.1
  refine ⟨ready,ok.1.2,fun le _ => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e _
  exact ⟨IteratorLocate.helper_kind e,trace (transfer (empty_image e le ready.size)) agrees ok.2 args⟩
end JsProof.Test262.ArrayLocaleResize
