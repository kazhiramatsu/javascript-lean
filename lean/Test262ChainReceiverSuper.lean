import Test262ChainReceiverHierarchy

/-!
Two method lookups. The outer call starts at the fresh instance. The inner call starts at the base prototype, preserving the instance receiver. The effect writes called and then context.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainReceiver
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
open ObjectBox (World State Brand put)
open ChainFlow (Ops run Runs run_iff data call_receiver)
open AssignmentProperty (Layout)

namespace Parent
open ClassDefault (Creates)

def baseBody (g : Hierarchy) (written : Bool) : Handler := fun h f receiver => do
  guard (f = .object g.parentMethod)
  pure (.normal .undef,save h written receiver)

def childBody (g : Hierarchy) (written : Bool) : Handler := fun h f receiver => do
  guard (f = .object g.childMethod)
  chain (inherited (baseBody g written) g.child.prototype receiver h)
    fun _ t => some (.normal .undef,t)

def dispatch (g : Hierarchy) (written : Bool) (self : ObjectId) (h : World) :=
  blank (childBody g written) h (.object self) false

theorem through_parent {h : World} {g : Hierarchy} {self : ObjectId} {o : Object}
    (child : data h (.object self) (str "method") (.object self) =
      some (.normal (.object g.childMethod),h))
    (home : h.node g.child.prototype = some o)
    (parent : o.prototype = some g.base.prototype)
    (base : data h (.object g.base.prototype) (str "method") (.object self) =
      some (.normal (.object g.parentMethod),h)) (written : Bool) :
    dispatch g written self h = some (.normal .undef,save h written (.object self)) := by
  rw [dispatch,blank_call child,childBody,permit rfl]
  change chain (inherited _ _ _ _) _ = _
  rw [inherited_call home parent base,baseBody,permit rfl]
  rfl

theorem separate_bases {h : World} {g : Hierarchy} {self : ObjectId}
    (child : data h (.object self) (str "method") (.object self) =
      some (.normal (.object g.childMethod),h))
    (base : data h (.object g.base.prototype) (str "method") (.object self) =
      some (.normal (.object g.parentMethod),h)) :
    ∀ calls, Objects.Get calls h self (key "method") (.object self) h.nodes.length
      (.normal (.object g.childMethod),h) ∧
      Objects.Get calls h g.base.prototype (key "method") (.object self) h.nodes.length
        (.normal (.object g.parentMethod),h) := by
  obtain ⟨_,_,ck,ceq,cg⟩ := ChainFlow.data_get child
  obtain ⟨_,_,bk,beq,bg⟩ := ChainFlow.data_get base
  cases ck; cases ceq; cases bk; cases beq
  exact fun calls => ⟨cg calls,bg calls⟩

def client (init written : Bool) : Option World := do
  let (g,h) ← setup init
  let (self,t) ← g.classOf.build h [] g.child.ctor
  let (.normal .undef,u) ← dispatch g written self (put t "foo" (.object self)) | none
  pure u

def Executed (init written : Bool) (t : World) : Prop :=
  ∃ g h self u, Built init g h ∧ Creates h g.classOf [] g.child.ctor self u ∧
    Creates h (.base g.base .empty) [] g.child.ctor self u ∧
    Runs (ops (childBody g written)) (put u "foo" (.object self))
      (.property (.object self) (str "method") (.object self))
      [.next false (.apply ())] (.normal .undef,t)

theorem client_iff {init written t} : client init written = some t ↔ Executed init written t := by
  constructor
  · intro ok
    obtain ⟨⟨g,h⟩,declared,ok⟩ := unpack ok
    obtain ⟨⟨self,u⟩,created,ok⟩ := unpack ok
    obtain ⟨⟨c,w⟩,called,ok⟩ := unpack ok
    obtain ⟨child,parent⟩ := constructed created
    cases c with
    | typeError | throwValue => cases ok
    | normal v =>
      cases v with
      | primitive d =>
        cases d <;> cases ok
        exact ⟨g,h,self,u,setup_iff.mp declared,child,parent,run_iff.mp called⟩
      | _ => cases ok
  · rintro ⟨_,_,_,_,declared,created,_,called⟩
    exact repack (setup_iff.mpr declared) (repack (ClassDefault.creates_iff.mpr created)
      (repack (run_iff.mpr called) rfl))

end Parent

end JsProof.Test262.ChainReceiver
