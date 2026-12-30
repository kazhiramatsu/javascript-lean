import Test262IntlConstructionRealm
import Test262IntrinsicTypeRules

/-!
Fresh valid requests allocate an extensible object with the selected prototype and brand. These facts depend on no particular host locale. The constructor and its prototype remain different, and the latter does not carry the instance's internal slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstruction
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service Request)

def callable : IntrinsicType.Callability :=
  fun i => [functionProto,ctor,objectCtor,functionCtor,symbolCtor,toStringId,callId].contains i

theorem typeofCtor : IntrinsicType.typeOf callable (.object ctor) = str "function" := rfl

theorem constructorParent (s : Service) (realm : Boxing.Realm Unit) :
    Lineage.objectGet realm (initial s) (.object ctor) =
      some (.normal (.object functionProto),initial s) := by
  rw [Lineage.object_agrees]
  rfl

structure Proper (s : Service) (r : Request) (h : Store) (i : ObjectId) (t : Store) : Prop where
  used : instanceOf s r h = some (i,t)
  constructorRead : Selected s h
  origin : Intl.Created (ops h) (fun _ => proto) s r ctor h i t
  fresh : h.node i = none
  parent : ∀ realm, Lineage.objectGet realm t (.object i) = some (.normal (.object proto),t)
  extensible : IntrinsicIntegrity.API.extensible.exec Integrity.ordinary t (.object i) =
    some (.normal (flag true),t)

theorem proper {s r h i t} (chosen : Selected s h)
    (ok : instanceOf s r h = some (i,t)) : Proper s r h i t := by
  have created := actual ok
  have info := allocation chosen ok
  refine ⟨ok,chosen,created,info.2.1,?_,
    IntrinsicIntegrity.Open.executed created.openObject .extensible⟩
  intro realm
  rw [Lineage.object_agrees]
  exact Lineage.direct_iff.mpr ⟨_,info.2.2,rfl⟩

theorem Proper.brand {s r i t} (p : Proper s r (initial s) i t) (args : List V) :
    proto ≠ i ∧
      Intl.Rejects (Intl.register (fun _ _ => false) i s) s.name (.object proto) args t ∧
      ¬ Intl.Rejects (Intl.register (fun _ _ => false) i s) s.name (.object i) args t := by
  have ne : proto ≠ i := by
    intro e
    have absent := p.fresh
    rw [← e] at absent
    cases absent
  exact Intl.separate (p.origin.branded (fun _ _ => false)) (by rw [Intl.register,ite_eq_right ne]) args t

def fresh (s : Service) (r : Request) :=
  bound s (initial s) && (instanceOf s r (initial s)).isSome

def Constructed (s : Service) (r : Request) := ∃ i t, Proper s r (initial s) i t

theorem constructed {s r} (ok : fresh s r = true) : Constructed s r := by
  rw [fresh,Bool.and_eq_true] at ok
  cases run : instanceOf s r (initial s) with
  | none => rw [run] at ok; cases ok.2
  | some p =>
    obtain ⟨i,t⟩ := p
    exact ⟨i,t,proper (selected ok.1) run⟩

/-- The only nonempty options object in this projection has a data
    property and therefore its lookup cannot call a user getter. -/
def languageOptions := plain.put (key "type") (.fresh (str "language"))

theorem language_read (h : Store) (call : Calls Unit) :
    let p := h.allocate languageOptions
    Get call p.2 p.1 (key "type") (.object p.1) 1 (.normal (str "language"),p.2) :=
  ⟨_,.own (h.node_allocate languageOptions) (Object.own_put _ _ _),.data⟩

end JsProof.Test262.IntlConstruction
