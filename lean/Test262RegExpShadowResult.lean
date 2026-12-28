import Test262RegExpShadowClass
import Test262RegExpShadowWrite

/-! A custom exec method constructs a fresh dense literal, writes
its non-index properties via ordinary Set and returns the array.
Leaving groups absent allows a prototype lookup during rendering. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpTemplate (text)
open RegExpMatchReject (put written)
open RegExpCallback (Action)

structure Override where
  entries : List Text
  index : Nat
  groups : Option Install
  deriving Lean.ToExpr

def Override.dense (p : Override) :=
  Arrays.literal (some RegExpSteps.ops.arrayPrototype) ((p.entries.map text).map some)

def position (p : Override) := Objects.Value.primitive (.number (.ofNat p.index))

def finish (i : ObjectId) (h : World) : Option Install → Option World
  | none => some h
  | some a => install (.result i) h a

def Finished (i : ObjectId) (h : World) (a : Option Install) (t : World) :=
  match a with
  | none => h = t
  | some desc => Installed (.result i) h desc t

theorem finished (ok : finish i h a = some t) : Finished i h a t := by
  cases a with
  | none => cases ok;rfl
  | some => exact installed ok

theorem ordinary_fields :
    Key.arrayIndex RegExpUnit.indexKey = none ∧ RegExpUnit.indexKey ≠ Assign.lengthKey ∧
    Key.arrayIndex RegExpUnit.groupsKey = none ∧ RegExpUnit.groupsKey ≠ Assign.lengthKey :=
  ⟨rfl,by decide,rfl,by decide⟩

def make (p : Override) (h : World) : Option (ObjectId × World) := do
  let o ← p.dense
  let (i,t) := h.allocate o
  let u ← put t i RegExpUnit.indexKey (position p)
  let w ← finish i u p.groups
  return (i,w)

def Made (p : Override) (h : World) (i : ObjectId) (t : World) :=
  ∃ o u w, p.dense = some o ∧ o.prototype = some RegExpSteps.ops.arrayPrototype ∧
    h.allocate o = (i,u) ∧ h.node i = none ∧ u.node i = some o ∧
    Objects.Set getter u i RegExpUnit.indexKey (position p) (.object i) 3 (.normal true,w) ∧
    Finished i w p.groups t

theorem made (ok : make p h = some (i,t)) : Made p h i t := by
  obtain ⟨o,dense,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,set,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,done,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨o,_,u,dense,(Arrays.literal_length dense).2,rfl,h.allocate_fresh o,h.node_allocate o,
    written set,finished done⟩

def action (p : Override) : Action := fun h _ _ => do
  let (i,t) ← make p h
  return (.normal (.object i),t)

theorem fresh_call (ok : action p h self args = some out) :
    ∃ i t, out = (.normal (.object i),t) ∧ Made p h i t := by
  obtain ⟨⟨i,t⟩,madeResult,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨i,t,rfl,made madeResult⟩

def custom (p : Override) :=
  RegExpCallback.install (RegExpTemplate.library frame) overrideId (action p)

theorem dynamic {p : Override} (ok : RegExpExec.Executes (custom p).exec h receiver s out)
    (method : RegExpExec.Read (custom p).exec h receiver RegExpExec.execKey
      (.normal (.object overrideId),u)) :
    ∃ i t, out = (.normal (some i),t) ∧ Made p u i t := by
  have hit := RegExpExec.run_iff.mpr ok
  rw [RegExpExec.run,RegExpExec.read_iff.mpr method] at hit
  change RegExpExec.dispatch (custom p).exec receiver s (.object overrideId) u = _ at hit
  obtain ⟨yes,called⟩ := RegExpCallback.dispatch (RegExpTemplate.library frame)
    overrideId (action p) u (.object receiver) [.primitive (.text s)]
  rw [RegExpExec.dispatch,custom,ite_eq_left yes,RegExpExec.call,called] at hit
  obtain ⟨_,first,last⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨i,t,rfl,done⟩ := fresh_call first
  cases last
  exact ⟨i,t,rfl,done⟩

end JsProof.Test262.RegExpShadow
