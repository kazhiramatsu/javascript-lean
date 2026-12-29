import Test262ShadowBaseProbe
import Test262GlobalConstructorProbe
import ObjectHasInstanceWalk

/-!
The Reflect.construct helper uses the candidate only as newTarget. Its
temporary allocation cannot escape the helper. A subsequent new expression
calls the constructor itself. The instanceof walk finds the first link.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowBase
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

inductive Mode where
  | plain | property | ctor
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | ctor (kind : Text)
  | instances (kind : Text)
  | parent (site : Site) (target : ObjectId)
  | extensible (want : Bool)
  | descriptor (site : Site) (key : Key) (request : Spec)
  | install (value : Text) (request : Spec)
  deriving Repr, Lean.ToExpr

def parent (site : Site) : Option ObjectId :=
  (realm.node site.id).bind Object.prototype

def checkKind (s : Text) := decide (s = ascii "function")

def approved (m : Mode) : Program → Bool
  | .ctor s => decide (m = .ctor) && checkKind s
  | .instances s => decide (m = .plain) && checkKind s
  | .parent site target => decide (m = .plain ∧ parent site = some target)
  | .extensible want => decide (m = .plain ∧ (realm.node Site.ctor.id).map Object.extensible = some want)
  | .descriptor site key r => decide (m = .property) && inspect realm site.id key r
  | .install value r => decide (m = .property) && inspect (changed value) fresh foo r

def prototype : Objects.HasInstance.Read (List ObjectId) :=
  fun h i => (h.node i).map fun o => (.normal o.prototype,h)

def Made (s : Text) :=
  s = ascii "function" ∧ Site.ctor.callable = true ∧
  GlobalConstructor.helper Site.ctor.constructible = some true ∧
  parent .ctor = some 1 ∧ Born realm fresh initial

def Twice (s : Text) :=
  s = ascii "function" ∧ Site.ctor.callable = true ∧ Born realm fresh initial ∧
  member initial Site.ctor.id (varKey "prototype") (.object Site.proto.id) ∧
  Objects.HasInstance.Visited prototype Site.proto.id initial fresh (.normal true,initial) ∧
  (∃ o, initial.node fresh = some o ∧ o.prototype = some Site.proto.id) ∧
  ∃ j u, Born initial j u ∧ fresh ≠ j ∧ u.node fresh = some instanceNode ∧
    validate u (.object fresh) = true

theorem made_iff : checkKind s = true ↔ Made s :=
  ⟨fun ok => ⟨of_decide_eq_true ok,rfl,GlobalConstructor.reflects true,rfl,created _⟩,
    fun ok => decide_eq_true ok.1⟩

theorem twice_iff : checkKind s = true ↔ Twice s := by
  have born := created realm
  have again := created initial
  exact ⟨fun ok => ⟨of_decide_eq_true ok,rfl,born,(inherits born).2.1,
      .found rfl,(inherits born).1,_,_,again,unique_pair born again⟩,
    fun ok => decide_eq_true ok.1⟩

def Installed (value : Text) :=
  Born realm fresh initial ∧ instanceNode.extensible = true ∧ instanceNode.own foo = none ∧
  Objects.Properties.Applies .object initial fresh foo setup (.normal (.object fresh),first) ∧
  first.node fresh = some inserted ∧ inserted.own foo = some (hidden .undef false) ∧
  Objects.Properties.Applies .object first fresh foo (update value)
    (.normal (.object fresh),changed value) ∧
  own (changed value) fresh foo = some (hidden (.primitive (.text value))) ∧
  validate (changed value) (.object fresh) = true

theorem installed (s : Text) : Installed s := by
  obtain ⟨born,ext,empty,write,arrived,present⟩ := added
  exact ⟨born,ext,empty,write,arrived,present,replaced s⟩

def Observed (mode : Mode) : Program → Prop
  | .ctor s => mode = .ctor ∧ Made s
  | .instances s => mode = .plain ∧ Twice s
  | .parent site target => mode = .plain ∧ parent site = some target
  | .extensible want => mode = .plain ∧ (realm.node Site.ctor.id).map Object.extensible = some want
  | .descriptor site key r => mode = .property ∧ Probed realm site.id key r
  | .install v r => mode = .property ∧ Installed v ∧ Probed (changed v) fresh foo r

theorem approved_iff : approved mode p = true ↔ Observed mode p := by
  cases p with
  | ctor => rw [approved,Observed,Bool.and_eq_true,decide_eq_true_eq,made_iff]
  | instances => rw [approved,Observed,Bool.and_eq_true,decide_eq_true_eq,twice_iff]
  | parent | extensible => rw [approved,Observed,decide_eq_true_eq]
  | descriptor => rw [approved,Observed,Bool.and_eq_true,decide_eq_true_eq,inspect_iff]
  | install =>
    rw [approved,Observed,Bool.and_eq_true,decide_eq_true_eq,inspect_iff]
    exact ⟨fun ok => ⟨ok.1,installed _,ok.2⟩,fun ok => ⟨ok.1,ok.2.2⟩⟩

end JsProof.Test262.ShadowBase
