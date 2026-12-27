import Test262ClassPrivateSharedAccess

/-!
A private method name comes from the description of the private
identifier. The title-only grammar cannot invoke that method.
Regular async, generator and async-generator methods share the same
name metadata without sharing an execution model.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

def construct (h : World) : Option (ObjectId × World) := do
  let (.normal i,t) ← Classes.construct applyCode h "C" | none
  return (i,t)

def target (site : Site) (h : World) (stat : Bool) : Option (ObjectId × World) :=
  if stat then some (site.owner,h) else construct h

def title (stat : Bool) (kind : Flavor) (want : Datum) : Option World := do
  let d := Design.title stat kind
  let (site,t) ← d.build
  let (i,h) ← target site t stat
  guard (decide (direct h (site.addr i d.label) = some (.object site.fn)))
  guard (decide (exposed h i = some (.object site.fn)))
  guard (decide (h.node site.fn = some d.metadata))
  guard (decide (observe h site.fn (key "name") .read = some (.primitive want)))
  return h

def Titled (stat : Bool) (kind : Flavor) (want : Datum) (h : World) :=
  let d := Design.title stat kind
  ∃ site t i, Built d site t ∧ target site t stat = some (i,h) ∧
    Direct h (site.addr i d.label) (.object site.fn) ∧ Exposed h i (.object site.fn) ∧
    h.node site.fn = some d.metadata ∧ Observed h site.fn (key "name") .read (.primitive want)

variable {h t : World} {stat : Bool} {kind : Flavor} {want : Datum} {i : ObjectId}

theorem construct_iff :
    construct h = some (i,t) ↔ Classes.construct applyCode h "C" = some (.normal i,t) := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,made,rest⟩ := unpack ok
    cases tag <;> cases rest
    exact made
  · intro made
    exact repack made rfl

theorem fresh (ok : construct h = some (i,t)) : h.node i = none := by
  have built := construct_iff.mp ok
  obtain ⟨info,_,next⟩ := unpack built
  obtain ⟨⟨tag,_⟩,_,done⟩ := unpack next
  cases tag <;> cases done
  exact h.allocate_fresh {prototype := some info.proto}

theorem title_iff : title stat kind want = some h ↔ Titled stat kind want h := by
  constructor
  · intro ok
    obtain ⟨⟨site,t⟩,built,ok⟩ := unpack ok
    obtain ⟨⟨i,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,name,done⟩ := unpack ok
    cases done
    exact ⟨site,t,i,build_iff.mp built,made,direct_iff.mp (of_decide_eq_true (guarded slot)),
      exposed_iff.mp (of_decide_eq_true (guarded read)),of_decide_eq_true (guarded node),
      observe_iff.mp (of_decide_eq_true (guarded name))⟩
  · rintro ⟨_,_,_,built,made,slot,read,node,name⟩
    unfold title
    refine repack (build_iff.mpr built) (repack made ?_)
    dsimp only
    rw [decide_eq_true (direct_iff.mpr slot),decide_eq_true (exposed_iff.mpr read),
      decide_eq_true node,decide_eq_true (observe_iff.mpr name)]
    rfl

theorem Titled.name (ok : Titled stat kind want h) : want = .text (ascii "#method") := by
  obtain ⟨site,t,i,_,_,_,_,node,_,_,_,found,value⟩ := ok
  generalize h.nodes.length = n at found
  cases found with
  | own there hit =>
    cases Option.some.inj (there.symm.trans node)
    cases Option.some.inj (hit.symm.trans (metadata_name _))
    cases value
    rfl
  | missing there absent _ | parent there absent _ _ =>
    cases Option.some.inj (there.symm.trans node)
    rw [metadata_name] at absent
    cases absent
end JsProof.Test262.ClassPrivateShared
