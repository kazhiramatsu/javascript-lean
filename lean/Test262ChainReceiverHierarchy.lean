import Test262ChainReceiverCall

/-!
Actual ordinary class descriptors, heritage selection and default constructor forwarding. The receiver is allocated with the derived constructor as newTarget.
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
open Objects.ClassDefinition (install method Defined select Selected)
open ClassDefault (Creates)

def add (h : World) (home : ObjectId) : Option (ObjectId × World) := do
  let (i,t) := h.allocate (GeneratorMeta.fn Brand.function.prototype "method" 0)
  let (.normal (.object owner),u) ← install t home (key "method") (method i) | none
  guard (owner = home)
  pure (i,u)

theorem added {h home i u} (ok : add h home = some (i,u)) :
    ∃ t, h.allocate (GeneratorMeta.fn Brand.function.prototype "method" 0) = (i,t) ∧
      Defined t home (key "method") (method i) u ∧
      ∀ calls receiver, Objects.Get calls u home (key "method") receiver 1
        (.normal (.object i),u) := by
  obtain ⟨⟨c,t⟩,installed,ok⟩ := unpack ok
  cases c with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | object owner =>
      obtain ⟨_,g,eq⟩ := unpack ok
      have same : owner = home := allowed g
      cases same
      cases eq
      have defn := Objects.ClassDefinition.install_iff.mp installed
      exact ⟨_,rfl,defn,fun calls receiver => defn.get calls receiver 0⟩
    | _ => cases ok

def heritage (parent : Layout) :=
  Objects.ClassDefinition.Callable.ordinary.ops parent.ctor Brand.function.prototype
    (fun h i => data (S := State) h (.object i) (str "prototype") (.object i))

def derive (h : World) (b : Layout) : Option (Layout × World) := do
  let (.normal p,t) ← select (heritage b) h (.object b.ctor) | none
  guard (p = ⟨b.ctor,some b.prototype⟩)
  ClassDefault.newClass t "Foo" 0 (some b)

theorem derived {h b c u} (ok : derive h b = some (c,u)) :
    ∃ t, Selected (heritage b) h (.object b.ctor) (.normal ⟨b.ctor,some b.prototype⟩,t) ∧
      ClassDefault.newClass t "Foo" 0 (some b) = some (c,u) := by
  obtain ⟨⟨status,t⟩,selected,ok⟩ := unpack ok
  cases status with
  | typeError | throwValue => cases ok
  | normal p =>
    obtain ⟨_,g,done⟩ := unpack ok
    have same : p = ⟨b.ctor,some b.prototype⟩ := allowed g
    cases same
    exact ⟨t,Objects.ClassDefinition.select_iff.mp selected,done⟩

structure Hierarchy where
  base : Layout
  parentMethod : ObjectId
  child : Layout
  childMethod : ObjectId

def setup (init : Bool) : Option (Hierarchy × World) := do
  let h := save ObjectBox.initial init .undef
  let (b,t) ← ClassDefault.newClass h "Base" 0 none
  let (m,t) ← add t b.prototype
  let (c,t) ← derive t b
  let (f,t) ← add t c.prototype
  pure (⟨b,m,c,f⟩,t)

def Built (init : Bool) (g : Hierarchy) (h : World) : Prop :=
  ∃ t u w, ClassDefault.newClass (save ObjectBox.initial init .undef) "Base" 0 none =
      some (g.base,t) ∧ add t g.base.prototype = some (g.parentMethod,u) ∧
    derive u g.base = some (g.child,w) ∧ add w g.child.prototype = some (g.childMethod,h)

theorem setup_iff {init g h} : setup init = some (g,h) ↔ Built init g h := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,parent,ok⟩ := unpack ok
    obtain ⟨⟨_,u⟩,defined,ok⟩ := unpack ok
    obtain ⟨⟨_,w⟩,extended,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,overridden,ok⟩ := unpack ok
    cases ok
    exact ⟨t,u,w,parent,defined,extended,overridden⟩
  · rintro ⟨_,_,_,base,first,next,second⟩
    exact repack base (repack first (repack next (repack second rfl)))

def Hierarchy.classOf (g : Hierarchy) : ClassDefault.Class :=
  .derived g.child (.base g.base .empty) .default

theorem constructed {g : Hierarchy} {h self t}
    (ok : g.classOf.build h [] g.child.ctor = some (self,t)) :
    Creates h g.classOf [] g.child.ctor self t ∧
    Creates h (.base g.base .empty) [] g.child.ctor self t := by
  have both := ClassDefault.creates_iff.mp ok
  exact ⟨both,ClassDefault.default_forwards both⟩

end Parent

end JsProof.Test262.ChainReceiver
