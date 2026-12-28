import Test262ChainMemberExpression

/-!
Ordinary class declaration, home-object binding, default construction and inherited super property access. The expression super['a'] and the identifier spelling carry the same reference and receiver on any heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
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
open ChainCall (Memory Store)

namespace Heritage
open ObjectBox (World State)
open AssignmentProperty (Layout)
open ChainReceiver (Handler constant)
open Objects.ClassDefinition (install method)
open ClassDefault (newClass Class)

def add (h : World) (home : ObjectId) (x : String) : Option (ObjectId × World) := do
  let (i,t) := h.allocate (GeneratorMeta.fn Brand.function.prototype x 0)
  let (.normal (.object owner),u) ← install t home (key x) (method i) | none
  guard (owner = home)
  pure (i,u)

theorem added {h home x i u} (ok : add h home x = some (i,u)) :
    ∃ t, h.allocate (GeneratorMeta.fn Brand.function.prototype x 0) = (i,t) ∧
      Objects.ClassDefinition.Defined t home (key x) (method i) u ∧
      ∀ calls receiver, Objects.Get calls u home (key x) receiver 1 (.normal (.object i),u) := by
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

inductive Site where
  | dot | computed | absent | base
  deriving Lean.ToExpr

def Site.name : Site → String
  | .dot => "dot"
  | .computed => "expr"
  | .absent => "undf2"
  | .base => "undf"

def Site.key : Site → V
  | .absent => str "b"
  | .computed => .primitive (.text [97])
  | _ => str "a"

def Site.tail : Site → String
  | .dot | .computed => "name"
  | _ => "c"

structure Hierarchy where
  parent : Layout
  child : Layout
  member : ObjectId
  baseId : ObjectId
  dotId : ObjectId
  computedId : ObjectId
  absentId : ObjectId

def Hierarchy.methodAt (g : Hierarchy) : Site → ObjectId
  | .dot => g.dotId
  | .computed => g.computedId
  | .absent => g.absentId
  | .base => g.baseId

def Hierarchy.home (g : Hierarchy) : Site → ObjectId
  | .base => g.parent.prototype
  | _ => g.child.prototype

def Hierarchy.create (g : Hierarchy) :=
  Class.derived g.child (.base g.parent .empty) .default

def setup (h : World) : Option (Hierarchy × World) := do
  let (a,t) ← newClass h "A" 0 none
  let (m,t) ← add t a.prototype "a"
  let (u,t) ← add t a.prototype "undf"
  let (b,t) ← ChainCall.makeChild t a
  let (d,t) ← add t b.prototype "dot"
  let (e,t) ← add t b.prototype "expr"
  let (f,t) ← add t b.prototype "undf2"
  pure (⟨a,b,m,u,d,e,f⟩,t)

def inherited (home : ObjectId) (site : Site) (receiver : V) (h : World) :=
  chain (Objects.SuperRef.resolve home (constant receiver) (constant site.key) h)
    fun ref t => run (ChainReceiver.ops fun _ _ _ => none)
      t (.property ref.base ref.name ref.receiver) [.next true (.index (str site.tail))]

theorem from_parent {home parent : ObjectId} {o : Object} {h : World}
    (node : h.node home = some o) (proto : o.prototype = some parent)
    (site : Site) (receiver : V) :
    inherited home site receiver h =
      run (ChainReceiver.ops fun _ _ _ => none)
        h (.property (.object parent) site.key receiver) [.next true (.index (str site.tail))] := by
  have resolved : Objects.SuperRef.resolve home (constant receiver) (constant site.key) h =
      some (.normal ⟨.object parent,site.key,receiver⟩,h) := by
    refine Objects.SuperRef.resolved.mpr ⟨h,o,rfl,rfl,node,?_⟩
    rw [proto]; rfl
  rw [inherited,resolved]
  rfl

theorem dot_computed (home : ObjectId) (receiver : V) (h : World) :
    inherited home .dot receiver h = inherited home .computed receiver h := rfl

def body (g : Hierarchy) (s : Site) : Handler := fun h f receiver => do
  guard (f = .object (g.methodAt s))
  inherited (g.home s) s receiver h

def invoke (g : Hierarchy) (s : Site) (h : World) (i : ObjectId) :=
  run (ChainReceiver.ops (body g s)) h
    (.property (.object i) (str s.name) (.object i)) [.next false (.apply ())]

theorem called {g : Hierarchy} {s : Site} {h : World} {i : ObjectId}
    (found : ChainFlow.data h (.object i) (str s.name) (.object i) =
      some (.normal (.object (g.methodAt s)),h)) :
    invoke g s h i = inherited (g.home s) s (.object i) h := by
  have getter : (ChainReceiver.ops (body g s)).read h (.object i) (str s.name) (.object i) =
      some (.normal (.object (g.methodAt s)),h) := found
  rw [invoke,ChainFlow.call_receiver (a := ()) (args := []) (u := h) getter rfl rfl]
  change body g s h (.object (g.methodAt s)) (.object i) = _
  rw [body,permit rfl]
  rfl

theorem forwarding {g : Hierarchy} {h i t}
    (built : g.create.build h [] g.child.ctor = some (i,t)) :
    ClassDefault.Creates h g.create [] g.child.ctor i t ∧
    ClassDefault.Creates h (.base g.parent .empty) [] g.child.ctor i t := by
  have ok := ClassDefault.creates_iff.mp built
  exact ⟨ok,ClassDefault.default_forwards ok⟩

end Heritage

end JsProof.Test262.ChainMember
