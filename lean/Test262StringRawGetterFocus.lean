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

/- A false flag in the source AST means the configurable field is
absent. The only accepted explicit spelling is configurable: true.
A new own accessor defaults both common fields to false. A conversion
retains the previous enumerable and any omitted configurable field. -/
def Slot.fields (s : Slot) (fn : ObjectId) : Objects.Properties.Fields :=
  {getter := some (some fn),configurable := if s.configurable then some true else none}

def Slot.expected (s : Slot) (fn : ObjectId) : Option Descriptor → Descriptor
  | none => (s.fields fn).complete
  | some d => (s.fields fn).merge d

theorem Slot.created (s : Slot) (fn : ObjectId) :
    s.expected fn none = .accessor (some fn) none false s.configurable := by
  cases s with | mk _ c => cases c <;> rfl

theorem Slot.converted (s : Slot) (fn : ObjectId) (v : Objects.Value) (w e c : Bool) :
    s.expected fn (some (.data v w e c)) =
      .accessor (some fn) none e (s.configurable || c) := by
  cases s with | mk _ b => cases b <;> rfl

theorem Slot.replaced (s : Slot) (fn : ObjectId) (get set : Option ObjectId) (e c : Bool) :
    s.expected fn (some (.accessor get set e c)) =
      .accessor (some fn) set e (s.configurable || c) := by
  cases s with | mk _ b => cases b <;> rfl

def present (h : World) (i fn : ObjectId) (s : Slot) (old : Option Descriptor) : Bool :=
  match (h.node i).bind (fun o => o.own s.site.key),user h fn with
  | some (.accessor (some j) setter e c),some ⟨none,.raise⟩ =>
    decide (j = fn ∧ Descriptor.accessor (some j) setter e c = s.expected fn old ∧ 0 < h.nodes.length)
  | _,_ => false

def Present (h : World) (i fn : ObjectId) (s : Slot) (old : Option Descriptor) :=
  (∃ o, h.node i = some o ∧ o.own s.site.key =
      some (s.expected fn old)) ∧
    user h fn = some throwingBody ∧
    StringScripts.call h (.object fn) (.object i) [] = some (raiseError h) ∧
    Get getter h i s.site.key (.object i) h.nodes.length (raiseError h)

theorem found (ok : present h i fn s old = true) : Present h i fn s old := by
  unfold present at ok
  cases hit : h.node i with
  | none => rw [hit] at ok; cases ok
  | some o =>
    rw [hit] at ok
    dsimp only [Option.bind] at ok
    split at ok
    next j setter e c own body =>
      obtain ⟨same,shape,room⟩ := of_decide_eq_true ok
      subst j
      refine ⟨⟨o,hit,own.trans (congrArg some shape)⟩,body,?_,?_⟩
      · rw [StringScripts.user_call body]
        rfl
      · cases size : h.nodes.length with
        | zero => rw [size] at room; cases room
        | succ => exact ⟨_,.own hit own,.getter⟩
    next => cases ok

theorem Present.created (ok : Present h i fn s none) :
    ∃ o, h.node i = some o ∧ o.own s.site.key =
      some (.accessor (some fn) none false s.configurable) := by
  have witness := ok.1
  rw [Slot.created] at witness
  exact witness

theorem Present.converted (ok : Present h i fn s (some (.data v w e c))) :
    ∃ o, h.node i = some o ∧ o.own s.site.key =
      some (.accessor (some fn) none e (s.configurable || c)) := by
  have witness := ok.1
  rw [Slot.converted] at witness
  exact witness

def checkpoint (h : World) (root i fn : ObjectId) (s : Slot) (old : Option Descriptor) : Option World := do
  let u ← reach h root i s.site
  if present u i fn s old then return u else none

def Trigger (h : World) (root i fn : ObjectId) (s : Slot) (old : Option Descriptor) (u : World) :=
  Reached h root i s.site u ∧ Present u i fn s old

theorem triggered (ok : checkpoint h root i fn s old = some u) : Trigger h root i fn s old u := by
  obtain ⟨v,hit,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next yes => cases done; exact ⟨reached hit,found yes⟩
  next => cases done

theorem Trigger.runs (ok : Trigger h root i fn s old u) :
    Objects.StringRaw.invoke operations h (.object root) [] 64 =
      some (.throwValue (.object u.nodes.length),(u.allocate (StringScripts.proto 6)).2) :=
  ok.1.fires (JsProof.Test262.StringRaw.read_iff.mpr ok.2.2.2.2)

end JsProof.Test262.StringRawGetter
