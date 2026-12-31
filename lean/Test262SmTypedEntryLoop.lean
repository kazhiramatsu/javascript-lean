import Test262SmTypedEntryPrimitive

/-!
Two nested array iterations. For each constructor, feed each delivered value to the body between iterator steps. Thread the actual assertion heap through both loops. The exact count includes repeated primitive values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEntry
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

open SmTypedShell (Ctor Group roster)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedArrays.Static (End)


open SmClassReject (Caught)
open SmTypedLoop (Completed Literal)
variable {α : Type} {subject : Ctor → α → Prop} {showItem : α → V}

def Step (subject : Ctor → α → Prop) (c : Ctor) (x : α) (s t : World) :=
  subject c x ∧ Checked .typeError s t

theorem paired {xs : List α} {c s t} (all : ∀ x ∈ xs, subject c x)
    (ok : Caught xs.length s t) : Visits (Step subject c) xs s t := by
  induction xs generalizing s with
  | nil => cases ok;exact .done
  | cons a xs ih =>
    cases ok with
    | more first tail =>
      exact .more ⟨all _ (.head _),first⟩ (ih (fun y hy => all y (.tail _ hy)) tail)

theorem caught {xs : List α} {c s t} (ok : Visits (Step subject c) xs s t) :
    Caught xs.length s t ∧ ∀ x ∈ xs, subject c x := by
  induction ok with
  | done => exact ⟨.done,fun _ h => by cases h⟩
  | more first _ ih =>
    refine ⟨.more first.2 ih.1,?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl|member
    · exact first.1
    · exact ih.2 x member

def Inner (showItem : α → V) (subject : Ctor → α → Prop) (xs : List α)
    (c : Ctor) (s t : World) :=
  SmTypedShell.Bound c ∧ Completed showItem (Step subject c) xs s t

def Nested (g : Group) (showItem : α → V) (subject : Ctor → α → Prop) (xs : List α) (s t : World) :=
  SmTypedShell.Loop g (Inner showItem subject xs) s t

theorem nested {g xs} (lit : Literal (xs.map showItem))
    (ok : ∀ c ∈ roster g, ∀ x ∈ xs, subject c x) :
    ∃ t, Nested g showItem subject xs HarnessSelf.initial t := by
  obtain ⟨t,visit⟩ := SmTypedShell.visit_all ok xs.length SmIntrinsicError.initial
  refine ⟨t,SmTypedShell.loop_iff.mpr ?_⟩
  clear ok
  generalize roster g = ctors at visit ⊢
  generalize HarnessSelf.initial = s at visit ⊢
  induction visit with
  | done => exact .done
  | more step _ tail =>
    exact .more ⟨step.1,SmTypedLoop.completed_iff.mpr ⟨lit,paired step.2.1 step.2.2⟩⟩ tail

theorem Nested.count {g xs s t} (ok : Nested g showItem subject xs s t) :
    t.nodes.length = s.nodes.length + (roster g).length*xs.length :=
  SmTypedShell.Loop.count ok fun _ _ _ step =>
    (caught (SmTypedLoop.completed_iff.mp step.2).2).1.post.1

theorem Nested.each {g xs s t c} (ok : Nested g showItem subject xs s t) (hit : c ∈ roster g) :
    Literal (xs.map showItem) ∧ ∀ x ∈ xs, subject c x := by
  obtain ⟨_,_,_,loop⟩ := SmTypedShell.Loop.each ok hit
  obtain ⟨lit,steps⟩ := SmTypedLoop.completed_iff.mp loop
  exact ⟨lit,(caught steps).2⟩

def PrimitiveCases (xs : List Atom) :=
  ∃ t, Nested .native Atom.value (fun c a => Stopped c a.value) xs HarnessSelf.initial t

theorem primitive_iff {xs : List Atom} :
    SmTypedLoop.drain (xs.map Atom.value) = some () ↔ PrimitiveCases xs := by
  constructor
  · intro ok
    exact nested (SmTypedLoop.drain_iff.mp ok) (fun c _ x _ => x.stopped c)
  · rintro ⟨_,run⟩
    have hit : Ctor.mk .int8 false ∈ roster .native := .head _
    exact SmTypedLoop.drain_iff.mpr (run.each hit).1

end JsProof.Test262.SmTypedEntry
