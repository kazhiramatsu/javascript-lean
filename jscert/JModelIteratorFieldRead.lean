import JModelIteratorOriginOwner
import Test262IteratorProperty

/-!
An optional assertion reads either the actual tag or the type of next. Reading the prototype precedes the assertion. Resolving a property on next then requires a further method lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFields
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)
open ArrayIteratorVM (load)
open IteratorOrigin (initial ready owner constant constant_iff expect expect_iff load_iff)
open IteratorObjects (nextKey tagKey)
open Test262.IteratorProperty (Field Test Observed KeyRead tag_resolved callable
  label target value trial writable)
open Flow.ObjectEffect (normal normal_iff)
variable {x : Source} {u : World} {p : Test262.IteratorProperty.Program}

theorem key_run (x : Source) :
    Ends (constant x.kind.globalId .toStringTag) x.heap () x.heap :=
  constant_iff.mpr ⟨x.kind.symbolId,x.heap,tag_resolved x⟩

def before (x : Source) (id : ObjectId) : Option Test → Code World Unit
  | none => .done ()
  | some (.tag t) =>
    (constant x.kind.globalId .toStringTag).bind fun _ =>
      expect id tagKey 1 (.primitive (.text t))
  | some (.typeName t) =>
    normal (load id nextKey 1) fun v =>
      insist (decide (IntrinsicType.typeOf (callable x.kind) v = .primitive (.text t))) (.done ())

theorem before_iff (ok : Started x) {q : Option Test} :
    Ends (before x x.kind.owner q) x.heap () u ↔ Observed x q ∧ u = x.heap := by
  constructor
  · intro ran
    cases q with
    | none =>
      cases relation.mp ran
      exact ⟨.skip,rfl⟩
    | some test =>
      cases test with
      | tag t =>
        obtain ⟨_,v,symbol,read⟩ := AsyncMachine.bind.mp ran
        obtain rfl := (AsyncMachine.unique symbol (key_run x)).2
        have got := expect_iff.mp read
        have eq := (Prod.mk.inj (got.deterministic (Test262.IteratorProperty.tag_read ok))).2
        subst u
        exact ⟨.tag (tag_resolved _) got,rfl⟩
      | typeName t =>
        obtain ⟨v,s,loaded,check⟩ := normal_iff.mp (relation.mp ran)
        have got := load_iff.mp (relation.mpr loaded)
        obtain ⟨same,final⟩ := AsyncMachine.checked.mp (relation.mpr check)
        cases relation.mp final
        have eq := (Prod.mk.inj (got.deterministic ok.owner_read)).2
        cases eq
        exact ⟨.typeName got (of_decide_eq_true same),rfl⟩
  · rintro ⟨obs,rfl⟩
    cases obs with
    | skip => exact relation.mpr .done
    | tag read got =>
      exact AsyncMachine.bind.mpr ⟨(),_,key_run x,expect_iff.mpr got⟩
    | typeName got same =>
      exact relation.mpr <| normal_iff.mpr ⟨_,_,relation.mp (load_iff.mpr got),
        relation.mp (AsyncMachine.checked.mpr ⟨decide_eq_true same,relation.mpr .done⟩)⟩

end JsProof.JSCert.Registered.IteratorFields
