import Test262TypedRABBatchInvoke
import Test262IteratorResizeEditSemantics

/-!
Only setup mutations and observations are shared with the borrowed
Array reader. Typed method calls always dispatch through invoke.
Each packet is checked against an actual successive byte image.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open IteratorResizeEdit (pack unpackCells transfer)

abbrev Packet := IteratorResizeEdit.Packet

def Command.run (vs : Views) (s : Buffer) (big : Bool) : Command → Option Buffer
  | .common a => a.exec vs s big
  | .direct x job caught => invoke big (vs.get x) s job caught

def Command.Runs (vs : Views) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (d : Block) : Command → Prop
  | .common a => a.Runs vs s e le b t d
  | .direct x job caught => Invoked (vs.get x) s e le b job caught t d

def step (c : Context) (big : Bool) (s : Packet) (a : Command) : Option Packet := do
  guard (a.legal c.mode)
  let t ← a.run c.setup.views (unpackCells s) big
  return pack t

structure Transition (c : Context) (e : Element) (le : Bool) (s : Packet) (a : Command) (b : Block)
    (t : Packet) (d : Block) : Prop where
  legal : a.legal c.mode = true
  action : ∃ raw, a.Runs c.setup.views (unpackCells s) e le b raw d ∧ t = pack raw
  stored : Image e le (unpackCells t) d

variable {b : Block} {e : Element} {le : Bool} {a : Command} {c : Context}

theorem runs {s t : Buffer} {vs : Views} (image : Image e le s b)
    (ok : a.run vs s (format e).big = some t) :
    ∃ d, a.Runs vs s e le b t d ∧ Image e le t d := by
  cases a with
  | common m => exact IteratorResizeEdit.runs (vs:=vs) (a:=m) image ok
  | direct x job caught =>
    obtain ⟨d,call⟩ := invoked (r:=vs.get x) (job:=job) (caught:=caught) image ok
    exact ⟨d,call,call.stored⟩

theorem transition {xs ys : Packet} (image : Image e le (unpackCells xs) b)
    (ok : step c (format e).big xs a = some ys) :
    ∃ d, Transition c e le xs a b ys d := by
  obtain ⟨_,mode,ok⟩ := unpack ok
  obtain ⟨u,done,ok⟩ := unpack ok
  cases ok
  obtain ⟨d,ran,after⟩ := runs (vs:=c.setup.views) (a:=a) image done
  exact ⟨d,guarded mode,⟨u,ran,rfl⟩,transfer after⟩
end JsProof.Test262.TypedRABBatch
