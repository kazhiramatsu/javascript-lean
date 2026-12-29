import Test262StringRawGetterReach
import Test262StringCodeGetter

/-! Identify the accessor by its object ID and the actual stored
function body. Calling it on the property receiver produces the same
abrupt completion as the external [[Get]] callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRawGetter
open Objects
open StringScripts (World user getter raiseError)
open StringRegExp (throwingBody)

structure Slot where
  site : Site
  configurable : Bool
  deriving Repr, Lean.ToExpr

def present (h : World) (i fn : ObjectId) (s : Slot) : Bool :=
  match (h.node i).bind (fun o => o.own s.site.key),user h fn with
  | some (.accessor (some j) none false c),some ⟨none,.raise⟩ =>
    decide (j = fn ∧ c = s.configurable ∧ 0 < h.nodes.length)
  | _,_ => false

def Present (h : World) (i fn : ObjectId) (s : Slot) :=
  (∃ o, h.node i = some o ∧ o.own s.site.key =
      some (.accessor (some fn) none false s.configurable)) ∧
    user h fn = some throwingBody ∧
    StringScripts.call h (.object fn) (.object i) [] = some (raiseError h) ∧
    Get getter h i s.site.key (.object i) h.nodes.length (raiseError h)

theorem found (ok : present h i fn s = true) : Present h i fn s := by
  unfold present at ok
  cases hit : h.node i with
  | none => rw [hit] at ok; cases ok
  | some o =>
    rw [hit] at ok
    dsimp only [Option.bind] at ok
    split at ok
    next j c own body =>
      obtain ⟨same,shape,room⟩ := of_decide_eq_true ok
      subst j
      subst c
      refine ⟨⟨o,hit,own⟩,body,?_,?_⟩
      · rw [StringScripts.user_call body]
        rfl
      · cases size : h.nodes.length with
        | zero => rw [size] at room; cases room
        | succ => exact ⟨_,.own hit own,.getter⟩
    next => cases ok

def checkpoint (h : World) (root i fn : ObjectId) (s : Slot) : Option World := do
  let u ← reach h root i s.site
  if present u i fn s then return u else none

def Trigger (h : World) (root i fn : ObjectId) (s : Slot) (u : World) :=
  Reached h root i s.site u ∧ Present u i fn s

theorem triggered (ok : checkpoint h root i fn s = some u) : Trigger h root i fn s u := by
  obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next yes => cases done; exact ⟨reached hit,found yes⟩
  next => cases done

theorem Trigger.runs (ok : Trigger h root i fn s u) :
    Objects.StringRaw.invoke operations h (.object root) [] 64 =
      some (.throwValue (.object u.nodes.length),(u.allocate (StringScripts.proto 6)).2) :=
  ok.1.fires (JsProof.Test262.StringRaw.read_iff.mpr ok.2.2.2.2)

end JsProof.Test262.StringRawGetter
