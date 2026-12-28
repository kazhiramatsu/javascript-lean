import Test262ChainCallRealm

/-!
The value seen by super()?.a is the unique receiver after binding to the explicit derived constructor's this slot. The heap witness includes the base class, selected heritage, newTarget property read and preservation of all earlier object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainCall
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)

open AssignmentProperty (Layout)
open Objects.ClassDefinition (select Selected)
open ClassDefault (newClass explicitBuild explicit_iff explicit base)
open ChainReceiver.Parent (heritage)

/-- The class construction rules have their own local state. Neither
class body references the ordinary function environment. Carry their
node list across, preserving the entire ordinary closure registry. -/
def project (h : Store) : ObjectBox.World := ⟨h.nodes,{}⟩
def merge (h : Store) (w : ObjectBox.World) : Store := ⟨w.nodes,h.extra⟩

def makeChild (h : ObjectBox.World) (a : Layout) : Option (Layout × ObjectBox.World) := do
  let (.normal p,t) ← select (heritage a) h (.object a.ctor) | none
  guard (p = ⟨a.ctor,some a.prototype⟩)
  newClass t "B" 0 (some a)

def Child (h : ObjectBox.World) (a b : Layout) (u : ObjectBox.World) :=
  ∃ t, Selected (heritage a) h (.object a.ctor)
      (.normal ⟨a.ctor,some a.prototype⟩,t) ∧ newClass t "B" 0 (some a) = some (b,u)

theorem child_iff {h a b u} : makeChild h a = some (b,u) ↔ Child h a b u := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,read,ok⟩ := unpack ok
    cases c with
    | normal p =>
      obtain ⟨_,g,done⟩ := unpack ok
      have eq : p = ⟨a.ctor,some a.prototype⟩ := allowed g
      cases eq
      exact ⟨t,Objects.ClassDefinition.select_iff.mp read,done⟩
    | _ => cases ok
  · rintro ⟨t,read,made⟩
    exact repack (Objects.ClassDefinition.select_iff.mpr read) (repack (permit rfl) made)

def construct (h : Store) : Option (ObjectId × Store) := do
  let (a,t) ← newClass (project h) "A" 0 none
  let (b,u) ← makeChild t a
  let (self,w) ← explicitBuild b.ctor a.ctor (base .empty) (.literal []) u [] b.ctor
  pure (self,merge h w)

def Constructed (h : Store) (self : ObjectId) (z : Store) :=
  ∃ a t b u w, newClass (project h) "A" 0 none = some (a,t) ∧ Child t a b u ∧
    SuperCall.Evaluates (explicit b.ctor a.ctor (base .empty) (.literal []) []) b.ctor
      {heap := u} (.normal self,⟨w,some self⟩) ∧
    z = merge h w

theorem construct_iff {h self z} : construct h = some (self,z) ↔ Constructed h self z := by
  constructor
  · intro ok
    obtain ⟨⟨a,t⟩,decl,ok⟩ := unpack ok
    obtain ⟨⟨b,u⟩,derived,ok⟩ := unpack ok
    obtain ⟨⟨_,w⟩,created,done⟩ := unpack ok
    cases done
    exact ⟨a,t,b,u,w,decl,child_iff.mp derived,
      ClassDefault.explicit_normal.mpr ⟨_,explicit_iff.mp created,rfl⟩,rfl⟩
  · rintro ⟨a,t,b,u,w,decl,derived,created,rfl⟩
    obtain ⟨_,built,eq⟩ := ClassDefault.explicit_normal.mp created
    cases eq
    exact repack decl (repack (child_iff.mpr derived) (repack (explicit_iff.mpr built) rfl))

theorem receiver {h self z} (ok : Constructed h self z) :
    z.extra = h.extra ∧
      ∃ (b : Layout) (u w : ObjectBox.World) (p : ObjectId),
        Objects.Get CompoundAccess.plain.calls u b.ctor (key "prototype") (.object b.ctor)
          u.nodes.length (.normal (.object p),w) ∧
        w.node self = none ∧ z.node self = some {prototype := some p} ∧
        ∀ j o, w.node j = some o → z.node j = some o := by
  obtain ⟨a,_,b,u,_,_,_,created,rfl⟩ := ok
  obtain ⟨_,⟨_,vs,forward,build⟩,eq⟩ := ClassDefault.explicit_normal.mp created
  cases eq
  cases forward
  obtain ⟨p,w,read,body⟩ := ClassDefault.built_iff.mp build
  cases body
  exact ⟨rfl,b,u,w,p,read,w.allocate_fresh {prototype := some p},
    w.node_allocate _,fun _ _ prior => Heap.allocate_preserves prior {prototype := some p}⟩

end JsProof.Test262.ChainCall
