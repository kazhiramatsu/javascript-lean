import Test262ClassPrivateFieldsKey

/-!
A computed name that fails before ToPropertyKey cannot invoke the
throwing getter or method body, run the initializer or reach a later
field. The failure theorem quantifies over those possible continuations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (Assertion Observed observe Verified)
open CompoundPrivate (applyCode)

open Objects.ClassDefinition (Field Pending)
open Objects.Compound.Property (Hooks)

inductive Expression where
  | reference
  | value (d : Datum)

def Early.expression (strict : Bool) (p : Early) (call : Classes.Apply) (owner : ObjectId)
    (h : World) : Expression → Option (Outcome Memory V)
  | .reference => (p.reference strict call owner h).map
      (fun out => out.map Objects.Value.primitive)
  | .value d => some (.normal (.primitive d),h)

def Early.pending (p : Early) : Field Expression :=
  ⟨false,.reference,.value p.initial⟩

def hooks : Hooks Memory := ⟨ClassPrivateBase.realm,fun _ _ _ h => (.typeError,h),
  fun _ _ => none⟩

def Early.run (strict : Bool) (p : Early) : Option World := do
  let (owner,h) ← p.prepare
  let (.typeError,t) ← ClassDefinition.capture hooks (p.expression strict applyCode owner)
    h [p.pending] | none
  caught t

def Stopped (strict : Bool) (p : Early) (t : World) :=
  ∃ owner h, p.prepare = some (owner,h) ∧ NoReceiver strict p h owner ∧
    ClassDefinition.Names hooks (p.expression strict applyCode owner) h [p.pending]
      (.typeError,h) ∧ Caught h t

variable {strict : Bool} {p : Early} {h t : World} {owner : ObjectId}

theorem NoReceiver.capture (bad : NoReceiver strict p h owner)
    (ops : Hooks Memory) (call : Classes.Apply) (other : List (Field Expression)) :
    ClassDefinition.capture ops (p.expression strict call owner) h (p.pending :: other) =
      some (.typeError,h) := by
  rw [ClassDefinition.capture,Early.pending,Early.expression,bad.abrupt]
  rfl

theorem NoReceiver.names (bad : NoReceiver strict p h owner)
    (ops : Hooks Memory) (call : Classes.Apply) (other : List (Field Expression)) :
    ClassDefinition.Names ops (p.expression strict call owner) h (p.pending :: other)
      (.typeError,h) := ClassDefinition.capture_iff.mp (bad.capture _ _ _)

theorem stopped_iff : p.run strict = some t ↔ Stopped strict p t := by
  constructor
  · intro ok
    obtain ⟨⟨owner,h⟩,entry,ok⟩ := unpack ok
    have bad := unbranded entry strict
    obtain ⟨_,failed,ok⟩ := unpack ok
    cases Option.some.inj ((bad.capture hooks applyCode []).symm.trans failed)
    exact ⟨owner,h,entry,bad,bad.names _ _ _,caught_iff.mp ok⟩
  · rintro ⟨_,_,entry,_,names,observed⟩
    exact repack entry (repack (ClassDefinition.capture_iff.mpr names) (caught_iff.mpr observed))

theorem all_names_fail (strict : Bool) (p : Early) : ∃ t, Stopped strict p t := by
  obtain ⟨owner,h,entry,_,_⟩ := p.prior
  have bad := unbranded entry strict
  refine ⟨_,owner,h,entry,bad,bad.names _ _ _,rfl,search_iff.mpr ?_⟩
  obtain ⟨_,first,member,_⟩ := p
  cases first <;> cases member <;> cases entry <;> rfl
end JsProof.Test262.ClassPrivateFields
