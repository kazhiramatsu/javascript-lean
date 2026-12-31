import Test262SmTypedShellCall

/-!
Each fresh actual TypeError enters the shared assert.throws execution in series. The typed-array factory is callable but lacks [[Construct]]. Preserve the post-descriptor heap through argument evaluation and the constructibility check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)


def methodValue (h : Store) : Option (Outcome Unit V) :=
  Objects.get deny h 10 (key "from") (.object 10) 2

def constructorOps : CallSequence.Constructors Unit :=
  ⟨fun _ i => if i = 12 then (TypedArrayBrands.Node.method method).constructible else decide (i = 10),
    fun _ _ _ _ => none⟩

def NeverConstruct (c : Ctor) :=
  CallSequence.Constructed constructorOps (created c) methodValue [] (.typeError,created c)

theorem refusal (c : Ctor) : NeverConstruct c :=
  CallSequence.construct_iff.mp rfl

abbrev Task := Ctor → Prop

def Visit (f : Task) (n : Nat) (c : Ctor) (h t : World) :=
  Bound c ∧ f c ∧ SmClassReject.Caught n h t

def Complete (g : Group) (f : Task) (n : Nat) :=
  Integrity.Holds .frozen (frozen g) ∧ ∃ t, Loop g (Visit f n) HarnessSelf.initial t

theorem visit_all {f : Task} {xs : List Ctor} (allowed : ∀ c ∈ xs, f c) (n : Nat)
    {h} (ready : Ready h) : ∃ t, Visits (Visit f n) xs h t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.done⟩
  | cons x xs ih =>
    obtain ⟨u,caught⟩ := SmClassReject.checked n ready
    have kept : Ready u := fun i o hit => caught.post.2 _ _ (ready i o hit)
    obtain ⟨t,rest⟩ := ih (fun c member => allowed c (.tail _ member)) kept
    exact ⟨t,.more ⟨bound _,allowed _ (.head _),caught⟩ rest⟩

theorem complete_iff {g f n} : Complete g f n ↔ ∀ c ∈ roster g, f c := by
  constructor
  · rintro ⟨_,t,run⟩ c hit
    obtain ⟨_,_,_,ok,_⟩ := run.each hit
    exact ok
  · intro all
    obtain ⟨_,iter⟩ := visit_all all n SmIntrinsicError.initial
    exact ⟨readonly g,_,loop_iff.mpr iter⟩

theorem count {f n g t} (ok : Loop g (Visit f n) HarnessSelf.initial t) :
    t.nodes.length = HarnessSelf.initial.nodes.length + (roster g).length*n :=
  Loop.count ok (fun _ _ _ step => step.2.2.post.1)

end JsProof.Test262.SmTypedShell
