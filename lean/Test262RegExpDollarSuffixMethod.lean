import Test262RegExpDollarSuffixCreate

/-! The assignment has ordinary Set semantics. Each new arrow
allocates an ordinary object when RegExpExec calls it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpDollarSuffix
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text Frame library)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)
open RegExpCursorStore (number)
open RegExpExec (execKey)

def fields (r : Row) :=
  StringScripts.proto 0 [(Assign.indexKey 0,.fresh (text r.matched)),
    (Assign.lengthKey,.fresh (number 1)),(key "index",.fresh (number r.position))]

theorem entries (r : Row) :
    (fields r).own (Assign.indexKey 0) = some (.fresh (text r.matched)) ∧
    (fields r).own Assign.lengthKey = some (.fresh (number 1)) ∧
    (fields r).own RegExpUnit.indexKey = some (.fresh (number r.position)) ∧
    (fields r).own (key "groups") = none := ⟨rfl,rfl,rfl,rfl⟩

def body (r : Row) : RegExpCallback.Action := fun h _ _ =>
  let (j,t) := h.allocate (fields r)
  some (.normal (.object j),t)

def installed (r : Row) (fn : ObjectId) :=
  RegExpCallback.install (library frame) fn (body r)

def fnObj := StringScripts.proto RegExpIterator.functionPrototype

def assign (h : World) : Option (ObjectId × World) := do
  let (fn,u) := h.allocate fnObj
  return (fn,← RegExpMatchReject.put u rx execKey (.object fn))

def Assigned (h : World) (fn : ObjectId) (t : World) :=
  ∃ u, h.allocate fnObj = (fn,u) ∧ h.node fn = none ∧
    Set StringScripts.getter u rx execKey (.object fn) (.object rx) 3 (.normal true,t)

theorem assigned (ok : assign h = some (fn,t)) : Assigned h fn t := by
  obtain ⟨u,put,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,rfl,h.allocate_fresh fnObj,RegExpMatchReject.written put⟩

def runExec (r : Row) (fn : ObjectId) (h : World) : Option (ObjectId × World) := do
  let (.normal (.object i),t) ← RegExpExec.get (installed r fn).exec h rx execKey | none
  guard (decide (i = fn))
  return t.allocate (fields r)

def Called (r : Row) (fn : ObjectId) (h : World) (j : ObjectId) (t : World) :=
  ∃ u, RegExpExec.Read (installed r fn).exec h rx execKey (.normal (.object fn),u) ∧
    u.allocate (fields r) = (j,t) ∧ u.node j = none ∧ t.node j = some (fields r) ∧
    RegExpExec.call (installed r fn).exec rx r.subject (.object fn) u =
      some (.normal (.object j),t)

theorem called (ok : runExec r fn h = some (j,t)) :
    Called r fn h j t ∧ RegExpExec.Executes (installed r fn).exec h rx r.subject (.normal (some j),t) := by
  obtain ⟨_,get,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next i u =>
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (GeneratorMeta.guarded seen)] at get
    cases done
    obtain ⟨yes,hit⟩ := RegExpCallback.dispatch (library frame) fn (body r) u
      (.object rx) [text r.subject]
    have read := RegExpExec.read_iff.mp get
    exact ⟨⟨u,read,rfl,u.allocate_fresh (fields r),u.node_allocate _,hit⟩,
      .normal read (.user yes (.normal hit rfl))⟩
  next => cases rest

end JsProof.Test262.RegExpDollarSuffix
