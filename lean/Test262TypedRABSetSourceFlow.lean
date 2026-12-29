import Test262TypedRABSetSourceMove
import Test262TypedRABSetSourceRead
import Test262TypedRABOriginEdit

/-!
Source growth never mutates the target. A successful or caught call
preserves the source. Both remain live through later assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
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
open TypedRABOrigin (Cells Sampled Compared values column below)

open TypedArrays.Transfer (scalarOffset Runs rawOps remote Present offset_normal target_live bad_source)
open TypedSetCopy (slots load Pair)
open TypedSetTables (Transferred)
open TypedRABOrigin (edit Edited edited)
open TypedRABBatch (validate)

structure Packet where
  source : Row
  target : Row
  deriving Lean.ToExpr, Repr

def step (vs : Views) (p : Packet) : Command → Option Packet
  | .update a => (edit (unpackCells p.source) a).map fun s => ⟨pack s,p.target⟩
  | .transfer x off fails =>
      (move (vs.get x) (unpackCells p.source) p.target off fails).map fun ys => ⟨p.source,ys⟩
  | .check ys => if p.target = ys then some p else none

def check (vs : Views) (s : Packet) : List Command → Bool
  | [] => true
  | a::rest =>
    match step vs s a with
    | none => false
    | some next => check vs next rest

structure Scene (fixed : Bool) (e d : Element) (le : Bool) (p : Packet)
    (b : Block) (h : Bytes) : Prop where
  source : Image e le (unpackCells p.source) b
  target : Target fixed d le p.target h

inductive Act (vs : Views) (fixed : Bool) (e d : Element) (le : Bool)
    (p : Packet) (b : Block) (h : Bytes) : Command → Packet → Block → Bytes → Prop where
  | update : Edited (unpackCells p.source) e le b a s u →
      Act vs fixed e d le p b h (.update a) ⟨pack s,p.target⟩ u h
  | call : Transfer fixed (vs.get x) e d le b off p.target h fails t →
      Act vs fixed e d le p b h (.transfer x off fails) ⟨p.source,ys⟩ b t
  | compare : Compared (dst fixed d) le h 6 (cell p.target) ys →
      Act vs fixed e d le p b h (.check ys) p b h

inductive Steps (vs : Views) (fixed : Bool) (e d : Element) (le : Bool) :
    Packet → Block → Bytes → List Command → Prop where
  | done : Scene fixed e d le p b h → Steps vs fixed e d le p b h []
  | more : Act vs fixed e d le p b h a q u t → Steps vs fixed e d le q u t rest →
      Steps vs fixed e d le p b h (a::rest)

variable {e d : Element} {fixed le : Bool} {b : Block} {h : Bytes} {vs : Views}
  {p q : Packet} {a : Command}

theorem act (scene : Scene fixed e d le p b h) (same : big e = big d)
    (ok : step vs p a = some q) :
    ∃ u t, Act vs fixed e d le p b h a q u t ∧ Scene fixed e d le q u t := by
  cases a with
  | update x =>
    obtain ⟨s,done,eq⟩ := Assign.map_some ok
    obtain ⟨u,write,image⟩ := edited (a:=x) scene.source done
    cases eq
    exact ⟨u,h,.update write,IteratorResizeEdit.transfer image,scene.target⟩
  | transfer x off fails =>
    obtain ⟨ys,done,eq⟩ := Assign.map_some ok
    obtain ⟨t,trace,after⟩ := moved (r:=vs.get x) (x:=off) (fails:=fails)
      scene.source same scene.target done
    cases eq
    exact ⟨b,t,.call trace,scene.source,after⟩
  | check ys =>
    rw [step] at ok
    split at ok
    · next matchAll => cases ok;exact ⟨b,h,.compare (scene.target.compare matchAll),scene⟩
    · cases ok

theorem steps {commands} (scene : Scene fixed e d le p b h) (same : big e = big d)
    (ok : check vs p commands = true) : Steps vs fixed e d le p b h commands := by
  induction commands generalizing p b h with
  | nil => exact .done scene
  | cons a rest ih =>
    rw [check] at ok
    cases result : step vs p a with
    | none => rw [result] at ok;cases ok
    | some q =>
      rw [result] at ok
      obtain ⟨u,t,trace,last⟩ := act scene same result
      exact .more trace (ih last ok)
end JsProof.Test262.TypedRABSetSource
