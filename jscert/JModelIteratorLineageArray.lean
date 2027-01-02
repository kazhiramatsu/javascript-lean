import JModelIteratorOriginOwner
import Test262IteratorLineage

/-!
The Array intrinsics are installed in the live source realm. Each prototype lookup uses the object produced by the previous operation. The second binding in the source is evaluated before the final assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorParents
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)
open IteratorOrigin (owner Completed parent parent_iff)
open ArrayIterator (Context)
open IteratorLineage (Verified left right)

def install (c : Context) : Code World Unit :=
  .read fun h =>
    .write (h.setNode 1 c.arrayPrototype) <| .read fun v =>
    .write (v.setNode 3 (proto c.kind.functionPrototype)) <| .read fun t =>
    .write {t with nodes := t.nodes ++
      [c.holder,proto c.kind.functionPrototype,IteratorObjects.method c.kind.functionPrototype]}
      (.done ())

theorem installed (c : Context) : Ends (install c) c.prior () c.world :=
  relation.mpr (Flow.Linear.runs_iff.mpr rfl)

def maybeParent (up : Bool) (i : ObjectId) : Code World ObjectId :=
  if up then parent i else .done i

theorem original {x : Source} (ok : Started x) (up : Bool) :
    let h := (Context.following x).heap
    Ends (maybeParent up x.kind.owner) h (left x up) h := by
  cases up
  · exact relation.mpr Flow.Runs.done
  · exact parent_iff.mpr (ArrayIterator.parent ok)

theorem array (x : Source) (up : Bool) :
    let c := Context.following x
    Ends (maybeParent up c.owner) c.heap (right x up) c.heap := by
  cases up
  · exact relation.mpr Flow.Runs.done
  · exact parent_iff.mpr (ArrayIterator.created (.following x)).parents.2

def both (p : IteratorLineage.Program) (i : ObjectId) : Code World (ObjectId × ObjectId) :=
  let c := Context.following p.first
  (install c).bind fun _ =>
    (ArrayIteratorVM.start c).bind fun j =>
      (parent j).bind fun second =>
        (maybeParent p.arrayParent second).bind fun b =>
          (maybeParent p.firstParent i).bind fun a =>
            .done (a,b)

theorem both_run {p : IteratorLineage.Program} (ok : Started p.first) :
    Ends (both p p.first.kind.owner) p.first.heap
      (left p.first p.firstParent,right p.first p.arrayParent) (Context.following p.first).heap := by
  have arr := ArrayIterator.created (.following p.first)
  exact AsyncMachine.bind.mpr ⟨(),_,installed (.following p.first),
    AsyncMachine.bind.mpr ⟨_,_,ArrayIteratorVM.entered arr,
    AsyncMachine.bind.mpr ⟨_,_,parent_iff.mpr arr.parents.1,
    AsyncMachine.bind.mpr ⟨_,_,array p.first p.arrayParent,
    AsyncMachine.bind.mpr ⟨_,_,original ok p.firstParent,relation.mpr Flow.Runs.done⟩⟩⟩⟩⟩

end JsProof.JSCert.Registered.IteratorParents
