import Test262TemplateFrozenWrite

/-!
verifyProperty on frozen Array data descriptors. The helper uses old length + 1 for array lengths, a distinct string for the other supported values, and probes enumerability and deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFrozen
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (Holds)
open TemplateValues.Template (cooked raw frozen)

namespace Probe

open JsProof.Test262.Properties (Enumerates delete same same_iff)
open Compound.ArithmeticNumber (sum)

structure Flags where
  enumerable : Bool
  writable : Bool
  configurable : Bool
  deriving Lean.ToExpr

structure Check where
  raw : Bool
  name : Text
  flags : Flags
  deriving Lean.ToExpr

def Check.id (c : Check) (i : ObjectId) := if c.raw then i+1 else i

def trial (name : Text) (old : V) : Option V := do
  if name = ascii "length" then
    let .primitive (.number n) := old | none
    pure (.primitive (.number (← sum n (.ofNat 1))))
  else
    match old with
    | .primitive (.number _) | .primitive (.big _) => none
    | _ => pure (if old = str "unlikelyValue" then str "unlikelyValue2" else str "unlikelyValue")

/-- Only own frozen data descriptors are recognized. The verification
operations do not restore or mask updates. Both trials fail in place. -/
def probe (h : Store) (i : ObjectId) (c : Check) : Option Unit := do
  let o ← h.node (c.id i)
  let .data old false e false ← o.own (.string c.name) | none
  guard (c.flags.enumerable = e)
  guard (c.flags.writable = false)
  guard (c.flags.configurable = false)
  let v ← trial c.name old
  guard (same old v = false)

variable {h : Store} {i : ObjectId} {c : Check}

structure Verified (h : Store) (i : ObjectId) (c : Check) : Prop where
  own : ∃ o old v, h.node (c.id i) = some o ∧
    o.own (.string c.name) = some (.data old false c.flags.enumerable false) ∧
    trial c.name old = some v ∧ same old v = false
  writable : c.flags.writable = false
  configurable : c.flags.configurable = false

theorem probe_iff : probe h i c = some () ↔ Verified h i c := by
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨d,own,ok⟩ := unpack ok
    cases d with
    | accessor => cases ok
    | data old w e config =>
      cases w with
      | true => cases ok
      | false =>
        cases config with
        | true => cases ok
        | false =>
          obtain ⟨_,enum,ok⟩ := unpack ok
          obtain ⟨_,write,ok⟩ := unpack ok
          obtain ⟨_,del,ok⟩ := unpack ok
          obtain ⟨v,hit,diff⟩ := unpack ok
          rw [← allowed enum] at own
          exact ⟨⟨o,old,v,node,own,hit,allowed diff⟩,allowed write,allowed del⟩
  · rintro ⟨⟨_,_,_,node,own,hit,diff⟩,write,del⟩
    exact repack node (repack own (repack (permit rfl) (repack (permit write)
      (repack (permit del) (repack hit (permit diff))))))

theorem enumeration (hit : h.node i = some o)
    (own : o.own (.string k) = some (.data old false e false)) :
    Enumerates h i (.string k) ↔ e = true := by
  constructor
  · intro ok
    cases ok with
    | own found see visible =>
      cases Option.some.inj (hit.symm.trans found)
      cases Option.some.inj (own.symm.trans see)
      exact visible
    | parent found miss =>
      cases Option.some.inj (hit.symm.trans found)
      exact nomatch own.symm.trans miss
  · intro visible
    exact .own hit own visible

/-- One verified descriptor gives the helper's enumerability result,
read, write attempt, readback distinct from the attempted value and
delete attempt, with the original heap surviving every operation. -/
theorem Verified.operations (ok : Verified h i c) (call : Calls Unit) :
    let j := c.id i
    let k := Key.string c.name
    (Enumerates h j k ↔ c.flags.enumerable = true) ∧
    (∃ old v, trial c.name old = some v ∧
      Get call h j k (.object j) 1 (.normal old,h) ∧
      Set call h j k v (.object j) 1 (.normal false,h) ∧
      get call h j k (.object j) 1 = some (.normal old,h) ∧ old ≠ v) ∧
    delete h j k = some (.normal false,h) := by
  obtain ⟨o,old,v,node,own,test,diff⟩ := ok.own
  have before : Get call h (c.id i) (.string c.name) (.object (c.id i)) 1 (.normal old,h) :=
    ⟨_,.own node own,.data⟩
  refine ⟨enumeration node own,⟨old,v,test,before,⟨_,.own node own,.readonly⟩,
    get_iff.mp before,?_⟩,?_⟩
  · intro eq
    exact nomatch diff.symm.trans ((same_iff ..).mpr eq)
  · simp only [delete,node,own]; rfl

def all (h : Store) (i : ObjectId) : List Check → Option Unit
  | [] => some ()
  | c::cs => do probe h i c; all h i cs

theorem all_iff : all h i cs = some () ↔ ∀ q ∈ cs, Verified h i q := by
  induction cs with
  | nil => exact ⟨fun _ _ mem => (nomatch mem),fun _ => rfl⟩
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,step,ok⟩ := unpack ok
      intro q mem
      cases mem with
      | head => exact probe_iff.mp step
      | tail _ h => exact ih.mp ok _ h
    · intro ok
      exact repack (probe_iff.mpr (ok _ (.head _))) (ih.mpr (fun _ mem => ok _ (.tail _ mem)))

end Probe

end JsProof.Test262.TemplateFrozen
