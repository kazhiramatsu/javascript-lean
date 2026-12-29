import Test262TypedLocaleResizeCheck
import Test262IteratorResizeEditCompact
import Test262IteratorStableGrammar
import Test262IteratorLocateProbe

/-!
Normal, unmodified numeric prototypes. One byte store per constructor
turn evolves through every write, resize and assertion. Only the short
active prefix is exported between statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

open IteratorResizeEdit (Packet pack unpackCells transfer)
open IteratorStable (empty empty_image Changed)

def direct (v : Views) (s : Packet) (x : Name) : Plan := ⟨v.get x,unpackCells s,none⟩

def traceOK (v : Views) (s : Packet) : List Command → Bool
  | [] => true
  | .mutate m::cs => m.valid (unpackCells s) && traceOK v (pack (m.apply (unpackCells s))) cs
  | .invoke x want::cs => check (direct v s x) want && traceOK v s cs

def observes : Command → Bool
  | .mutate _ => false
  | .invoke .. => true

def initial (s : Setup) := pack (empty s.initial)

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
end JsProof.Test262.TypedLocaleResize
