import Test262IteratorResizeEditCompact
import Test262IteratorLocateProbe

/-!
A single byte image is shared by all four views. Every decoded
command either inspects it or returns the exact successor image.
The encoded packet between commands retains all live elements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


def doubled : Mutation := .fill ⟨0,none,.doubled⟩
def total : Region := ⟨0,none⟩

def Source.check (vs : Views) (s : Buffer) (big : Bool) (xs : List Datum) : Source → Bool
  | .reader => gather s xs
  | .view x => equal s (vs.get x) big xs
  | .whole => equal s total big xs

def Source.Observed (vs : Views) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (xs : List Datum) : Source → Prop
  | .reader => Gathered e le s b xs
  | .view x => Equal (vs.get x) e le b xs
  | .whole => Equal total e le b xs

def change (s : Buffer) (m : Mutation) : Option Buffer := do
  guard (m.valid s)
  return m.apply s

def Command.exec (vs : Views) (s : Buffer) (big : Bool) : Command → Option Buffer
  | .update m => change s m
  | .writeData => change s doubled
  | .call x j => j.run (vs.get x) s big
  | .check source xs => if source.check vs s big xs then some s else none

def Command.Runs (vs : Views) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (last : Block) : Command → Prop
  | .update m => IteratorStable.Changed e le s b m last ∧ t = m.apply s
  | .writeData => IteratorStable.Changed e le s b doubled last ∧ t = doubled.apply s
  | .call x job => Effect (vs.get x) job e le s b t last
  | .check source xs => source.Observed vs s e le b xs ∧ t = s ∧ last = b

def step (c : Context) (big : Bool) (s : Packet) (a : Command) : Option Packet := do
  guard (a.legal c.mode)
  let t ← a.exec c.setup.views (unpackCells s) big
  return pack t

structure Transition (c : Context) (e : Element) (le : Bool) (s : Packet) (a : Command) (b : Block)
    (t : Packet) (last : Block) : Prop where
  legal : a.legal c.mode = true
  action : ∃ raw, a.Runs c.setup.views (unpackCells s) e le b raw last ∧ t = pack raw
  stored : Image e le (unpackCells t) last

variable {s t : Buffer} {b : Block} {e : Element} {le : Bool} {vs : Views} {c : Context}

theorem changed {m : Mutation} (image : Image e le s b) (ok : change s m = some t) :
    ∃ last, (IteratorStable.Changed e le s b m last ∧ t = m.apply s) ∧ Image e le t last := by
  obtain ⟨_,yes,ok⟩ := unpack ok
  cases ok
  obtain ⟨last,action,after⟩ := IteratorStable.change (m:=m) image (guarded yes)
  exact ⟨last,⟨action,rfl⟩,after⟩

theorem observed {xs source} (image : Image e le s b)
    (ok : Source.check vs s (format e).big xs source = true) :
    Source.Observed vs s e le b xs source := by
  cases source with
  | reader => exact gathered image ok
  | view _ | whole => exact matched image ok

theorem runs {a : Command} (image : Image e le s b)
    (ok : a.exec vs s (format e).big = some t) :
    ∃ last, a.Runs vs s e le b t last ∧ Image e le t last := by
  cases a with
  | update m => exact changed (m:=m) image ok
  | writeData => exact changed (m:=doubled) image ok
  | call x job =>
    obtain ⟨last,ran⟩ := effect (job:=job) (r:=vs.get x) image ok
    exact ⟨last,ran,ran.result⟩
  | check source xs =>
    rw [Command.exec] at ok
    split at ok
    · next yes =>
      cases ok
      exact ⟨b,⟨observed image yes,rfl,rfl⟩,image⟩
    · cases ok

theorem transition {a : Command} {xs ys : Packet} (image : Image e le (unpackCells xs) b)
    (ok : step c (format e).big xs a = some ys) :
    ∃ last, Transition c e le xs a b ys last := by
  obtain ⟨_,mode,ok⟩ := unpack ok
  obtain ⟨u,done,ok⟩ := unpack ok
  cases ok
  obtain ⟨last,ran,after⟩ := runs (vs:=c.setup.views) (a:=a) image done
  exact ⟨last,guarded mode,⟨u,ran,rfl⟩,transfer after⟩
end JsProof.Test262.IteratorResizeEdit
