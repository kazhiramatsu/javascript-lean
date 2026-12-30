import Test262RegExpExecOrderRealm
import Test262RegExpParse

/-! The extracted method is invoked with no input. All test objects
are temporary. Object.create retains its prototype link and assigns a
fresh identity distinct from any parent with a matcher. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

inductive BadReceiver where
  | primitive (v : Values.Datum)
  | plain
  | array
  | derived (pat : Option String)
  deriving Lean.ToExpr, Repr

def slots (parent : Option (ObjectId × RegExpCore.Code)) : RegExpCore.Slots :=
  fun i => parent.bind fun p => if i = p.1 then some p.2 else none

structure Probe where
  receiver : Objects.Value
  heap : World
  parent : Option (ObjectId × RegExpCore.Code) := none

def child (h : World) (p : ObjectId) (slot : Option RegExpCore.Code) : Probe :=
  ⟨.object h.nodes.length,Creation.start h (some p),slot.map fun c => (p,c)⟩

theorem created (h : World) (p : ObjectId) (slot : Option RegExpCore.Code) :
    Creation.Creates RegExpDuck.hooks h (some p) none
      (.normal (child h p slot).receiver,(child h p slot).heap) ∧
    h.node h.nodes.length = none ∧
    (child h p slot).heap.node h.nodes.length = some (Creation.blank (some p)) :=
  ⟨.empty,h.allocate_fresh (Creation.blank (some p)),h.node_allocate (Creation.blank (some p))⟩

theorem no_inheritance {h : World} (ok : h.node p = some o) (c : RegExpCore.Code) :
    let b := child h p (some c)
    slots b.parent p = some c ∧ slots b.parent h.nodes.length = none := by
  have ne : h.nodes.length ≠ p := by
    intro eq
    rw [← eq,(created h p (some c)).2.1] at ok
    cases ok
  change (if p = p then some c else none) = _ ∧
    (if h.nodes.length = p then some c else none) = _
  exact ⟨ite_eq_left rfl,ite_eq_right ne⟩

def probe : BadReceiver → Option Probe
  | .primitive v => some ⟨.primitive v,initial,none⟩
  | .plain => some ⟨.object initial.nodes.length,(initial.allocate (proto 0)).2,none⟩
  | .array => do
    let a ← Arrays.literal (some 1) []
    return ⟨.object initial.nodes.length,(initial.allocate a).2,none⟩
  | .derived none =>
    if resolve initial (createPaths ++ RegExpDuck.basePaths) then
      some (child initial StringFlags.prototype none)
    else none
  | .derived (some spelling) => do
    guard (resolve initial createPaths)
    let src ← RegExpSyntax.literal spelling
    let (x,h) := RegExpCursor.create src initial
    return child h x.id (some x.code)

def checkBrand (r : BadReceiver) : Bool :=
  resolve initial callPaths &&
  match probe r with
  | none => false
  | some b => match b.receiver with
    | .object i => (slots b.parent i).isNone
    | _ => true

def Rejected (r : BadReceiver) :=
  Resolved initial callPaths ∧
  ∃ b, probe r = some b ∧
    ∀ arg, RegExpCore.exec RegExpSteps.ops (slots b.parent) b.heap b.receiver arg =
      some (.typeError,b.heap)

theorem rejected (ok : checkBrand r = true) : Rejected r := by
  obtain ⟨yes,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨resolved yes,?_⟩
  split at hit
  next => cases hit
  next b eq =>
    refine ⟨b,eq,fun arg => ?_⟩
    split at hit
    next i rx =>
      rw [rx]
      exact RegExpCore.unbranded (Option.isNone_iff_eq_none.mp hit) _ _ _
    next _ ne =>
      cases rx : b.receiver with
      | object i => exact False.elim (ne i rx)
      | _ => rfl

end JsProof.Test262.RegExpExecOrder
