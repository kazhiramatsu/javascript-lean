import FlowClassRegExpAccess
import Test262RegExpMatchCustom

/-! A custom species constructor is a fresh function with a distinct
    prototype. The implicit receiver is allocated before calling its body,
    even when the body returns some other object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open RegExpConstructor (protoKey)
open SpeciesConstructor (ctorKey)
open Values (Text)

def constructorFunction : Code ObjectId :=
  (allocate functionObject).bind fun fn =>
  (allocate (proto 0 [(ctorKey,BoxedBrand.link fn)])).bind fun p =>
    let f := functionObject.put protoKey (.data (.object p) true false false)
    .read fun h => .write (h.setNode fn f) (.done fn)

theorem closure_effect (h) : effect constructorFunction h = some (closure h) := rfl

abbrev Handler (A : Type) := A → ObjectId → List V → OutcomeCode RegExpMatchAll.Matcher

def invoke (fn : ObjectId) (body : A) (call : Handler A) (i : ObjectId) (f : Text) :=
  (AccessFlow.load fn protoKey).bind fun
  | .object p => (allocate (proto p)).bind fun j => call body j (args i f)
  | _ => .blocked "no prototype object for species constructor"

theorem invoke_iff {call : Handler A} {eval : Callback A}
    (ok : ∀ b self vs, Flow.Effect.Implements machine (call b self vs)
      (fun h => eval b h self vs)) (fn body i f) :
    Flow.Effect.Implements machine (invoke fn body call i f)
      (fun h => custom fn body eval h i f) := by
  intro h out t
  rw [invoke,Runs.bind_iff,custom_iff]
  constructor
  · rintro ⟨v,u,get,rest⟩
    cases v with
    | object p =>
      obtain ⟨j,w,alloc,entered⟩ := Runs.bind_iff.mp rest
      have fresh : u.allocate (proto p) = (j,w) :=
        Option.some.inj (Flow.Linear.runs_iff.mp alloc)
      cases fresh
      exact ⟨p,u,_,_,AccessFlow.reads.mp get,rfl,u.allocate_fresh (proto p),u.node_allocate (proto p),
        (ok body _ _).mp entered⟩
    | _ => cases rest
  rintro ⟨p,u,j,w,get,alloc,_,_,entered⟩
  exact ⟨.object p,u,AccessFlow.reads.mpr get,
    .bind (Flow.Linear.runs_iff.mpr (congrArg some alloc)) ((ok body j _).mpr entered)⟩

end JsProof.Test262.RegExpMatch.SpeciesFlow
