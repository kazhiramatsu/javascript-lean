import Test262TypedRABSetTargetCall
import Test262IteratorFragments

/-!
All changes refer to one retained buffer. The commands include each
expected fault, each comparison on taFull and each subsequent write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled region)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABSetSource (entries entry replace replace_length toIndex offset numeric)

open TypedRABSetSource (width)
open TypedRABOrigin (Compared)

open TypedArrayFamily (Visits)
open ForOf.Resize (constructors)

def begin (s : Setup) : Packet := pack (IteratorStable.empty s.initial)

def step (vs : Views) (p : Packet) : Command → Option Packet
  | .resize n => if n ≤ 8 then some (pack ((unpackCells p).after n)) else none
  | .check ys => if p = ys then some p else none
  | .call x arg off expected => invoke (vs.get x) p arg off expected

def check (vs : Views) (s : Packet) : List Command → Bool
  | [] => true
  | a::rest =>
    match step vs s a with
    | none => false
    | some next => check vs next rest

def Command.asserts : Command → Bool
  | .check _ | .call _ _ _ .range | .call _ _ _ .type => true
  | _ => false

def Script.ready (p : Script) := p.setup.valid && p.commands.any Command.asserts

def verify (p : Script) := p.ready && check p.setup.views (begin p.setup) p.commands

inductive Act (vs : Views) (e : Element) (le : Bool) (p : Packet) (b : Block) :
    Command → Block → Prop where
  | resize : Resizable.Resize 0 b (n*e.bytes) true (true,t) → Act vs e le p b (.resize n) t
  | compare : Compared (full.record e b) le b.data p.length (cell p) ys →
      Act vs e le p b (.check ys) b
  | call : Called (vs.get x) e le b arg off expected t →
      Act vs e le p b (.call x arg off expected) t

inductive Steps (vs : Views) (e : Element) (le : Bool) :
    Packet → Block → List Command → Prop where
  | done : Image e le (unpackCells p) b → Steps vs e le p b []
  | more : Act vs e le p b a t → Steps vs e le q t rest → Steps vs e le p b (a::rest)

structure Visit (p : Script) (le : Bool) (e : Element) : Prop where
  fullView : (full.view e).offset % e.bytes = 0 ∧ (full.view e).Fits (p.setup.initial*e.bytes)
  helper : ∀ derived, TypedRABFill.bigBranch e derived = some (big e)
  trace : Steps p.setup.views e le (begin p.setup) (extent e p.setup.initial zeros) p.commands

structure Passed (p : Script) : Prop where
  setup : p.setup.Ready
  observed : p.commands.any Command.asserts = true
  loop : ∀ le enabled, Visits (Visit p le) (constructors enabled)

theorem act {vs e le p b a q} (image : Image e le (unpackCells p) b)
    (ok : step vs p a = some q) :
    ∃ t, Act vs e le p b a t ∧ Image e le (unpackCells q) t := by
  cases a with
  | resize n =>
    rw [step] at ok
    split at ok
    · next small =>
      cases ok
      obtain ⟨t,resize,last⟩ := image.change small
      exact ⟨t,.resize resize,IteratorResizeEdit.transfer last⟩
    · cases ok
  | check ys =>
    rw [step] at ok
    split at ok
    · next equal => cases ok; exact ⟨b,.compare (observed image equal),image⟩
    · cases ok
  | call x arg off expected =>
    obtain ⟨t,did,last⟩ := called (r:=vs.get x) (arg:=arg) (x:=off) (expected:=expected) image ok
    exact ⟨t,.call did,last⟩

theorem steps {vs e le p b commands} (image : Image e le (unpackCells p) b)
    (ok : check vs p commands = true) : Steps vs e le p b commands := by
  induction commands generalizing p b with
  | nil => exact .done image
  | cons a rest ih =>
    rw [check] at ok
    cases result : step vs p a with
    | none => rw [result] at ok;cases ok
    | some q =>
      rw [result] at ok
      obtain ⟨_,did,last⟩ := act image result
      exact .more did (ih last ok)

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  obtain ⟨ready,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp ready
  have setup := Setup.ready valid
  refine ⟨setup,seen,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e _
  exact ⟨IteratorResize.construct (r:=full) (Nat.zero_le _) e,
    fun derived => (TypedRABFill.branch e derived).trans (congrArg some (TypedRABOrigin.kind e)),
    steps (IteratorResizeEdit.transfer (IteratorStable.empty_image e le setup.size)) ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.TypedRABSetTarget
