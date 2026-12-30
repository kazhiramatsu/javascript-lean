import ObjectRegExpFrozen
import ObjectIntegrityOrdinary
import Test262RegExpStrictResetRead

/-! Resolve and freeze a real literal. Use SetIntegrityLevel's
ordinary prevent-extensions and own-property walk. This leaves
the compiled matcher available on the same identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpFrozen
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpStrictReset (objectId)
open Integrity (ordinary protect)

def freezeId := RegExpStrictReset.initial.nodes.length
def readId := freezeId + 1

def initial : World :=
  let h := RegExpStrictReset.initial
  let o := (h.node objectId).getD {}
  let fn := proto functionPrototype
  let o := (o.put (key "freeze") (BoxedBrand.link freezeId)).put
    (key "getOwnPropertyDescriptor") (BoxedBrand.link readId)
  let t := h.setNode objectId o
  {t with nodes := t.nodes ++ [fn,fn]}

def objectLookup : Lookup := ⟨globalId,key "Object",.object objectId⟩
def freezePath : List Lookup :=
  [objectLookup,⟨objectId,key "freeze",.object freezeId⟩]
def descriptorPath : List Lookup :=
  [objectLookup,⟨objectId,key "getOwnPropertyDescriptor",.object readId⟩]

def frozen := protect .frozen StringFlags.literal
def desc := Objects.Descriptor.data (.primitive (.number .posZero)) false false false

theorem properties :
    frozen.own lastKey = some desc ∧ frozen.extensible = false ∧
    frozen.prototype = some StringFlags.prototype := ⟨rfl,rfl,rfl⟩

theorem unique : StringFlags.literal.Unique := by
  change [lastKey].Nodup
  exact List.nodup_cons.mpr ⟨(fun h => by cases h),List.nodup_nil⟩

def Installed (h : World) (i : ObjectId) := h.node i = some frozen

def setup (s : RegExpSyntax.Literal) : Option (Context × World) := do
  let (x,h) := RegExpCursor.create s initial
  if resolve h freezePath then
    let (.normal (.object j),t) ← Integrity.apply ordinary h (.object x.id) (.set .frozen) | none
    if j = x.id then some (x,t) else none
  else none

def Frozen (s : RegExpSyntax.Literal) (x : Context) (t : World) :=
  ∃ h, RegExpCursor.create s initial = (x,h) ∧ initial.node x.id = none ∧
    h.node x.id = some StringFlags.literal ∧ x.code = s.code ∧ Resolved h freezePath ∧
    Integrity.Runs ordinary h x.id (.set .frozen) (.normal true,t) ∧
    Integrity.apply ordinary h (.object x.id) (.set .frozen) = some (.normal (.object x.id),t) ∧
    t = h.setNode x.id frozen ∧ Installed t x.id

theorem prepared (ok : setup s = some (x,t)) : Frozen s x t := by
  let a := RegExpCursor.create s initial
  obtain ⟨fresh,node,code⟩ := RegExpCursor.allocated s initial
  have run : Integrity.run ordinary a.2 a.1.id (.set .frozen) =
      some (.normal true,a.2.setNode a.1.id frozen) := Integrity.run_set node unique .frozen
  have done : Integrity.apply ordinary a.2 (.object a.1.id) (.set .frozen) =
      some (.normal (.object a.1.id),a.2.setNode a.1.id frozen) := by
    rw [Integrity.apply,run]; rfl
  unfold setup at ok
  dsimp only at ok
  split at ok
  next seen =>
    rw [done] at ok
    change (if a.1.id = a.1.id then some (a.1,a.2.setNode a.1.id frozen)
      else none) = some (x,t) at ok
    rw [ite_eq_left rfl] at ok
    cases ok
    exact ⟨a.2,rfl,fresh,node,code,resolved seen,Integrity.run_iff.mp run,done,rfl,
      Heap.node_setNode node _⟩
  next => cases ok

end JsProof.Test262.RegExpFrozen
