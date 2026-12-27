import Test262StringRegExpRealm

/-! ECMA-262 (2025) §§6.2.6, 10.1.6 and 20.1.2.4.
Define a new own symbol property through the ordinary descriptor
object, including its actual getter identity. An own undefined value
falls back to the matcher slot. A throwing accessor preempts it. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringRegExp
open Objects
open StringScripts (State World matchKey getter proto user raiseError)
open PrimitiveHome (key)

inductive Attribute where
  | throwing | undef
  deriving Repr, Lean.ToExpr

def hooks : Objects.Properties.Hooks State :=
  ⟨getter,fun h i => StringScripts.callable h (.object i)⟩

def throwingBody : StringScripts.Body := ⟨none,.raise⟩

def attributes (h : World) : Attribute → ObjectId × World
  | .throwing =>
    let (i,t) := h.allocate (proto 0)
    let (fn,u) := t.allocate {}
    let v := u.setNode i (proto 0 [(key "get",.fresh (.object fn))])
    (i,{v with extra.bodies := (fn,throwingBody) :: v.extra.bodies})
  | .undef => h.allocate (proto 0 [(key "value",.fresh .undef)])

def define (h : World) (i : ObjectId) (attr : Attribute) :=
  let (a,t) := attributes h attr
  Objects.Properties.defineProperty .object hooks t 3 (.object i) matchKey (.object a)

def Installed (h : World) (i : ObjectId) (attr : Attribute) (t : World) : Prop :=
  let a := attributes h attr
  ∃ d u before after, Objects.Properties.toDescriptor hooks a.2 3 (.object a.1) = some (.normal d,u) ∧
    d.valid = true ∧ u.node i = some before ∧ Objects.Properties.Applied before matchKey d after ∧
    t.node i = some after ∧ t = u.setNode i after ∧
    after.prototype = before.prototype ∧ ∀ k, k ≠ matchKey → after.own k = before.own k

theorem installed (ok : define h i attr = some (.normal (.object i),t)) :
    Installed h i attr t := by
  obtain ⟨d,u,before,after,desc,valid,hit,applied,node,eq⟩ :=
    Objects.Properties.successful_definition (hooks:=hooks) (h:=(attributes h attr).2)
      (fuel:=3) (v:=.object (attributes h attr).1) (k:=matchKey) ok
  exact ⟨d,u,before,after,desc,valid,hit,applied,node,eq,applied.frame.1,applied.frame.2.2⟩

def shape (t : World) (i : ObjectId) (attr : Attribute) : Bool :=
  match (t.node i).bind (fun o => o.own matchKey),attr with
  | some (.data (.primitive .undef) false false false),.undef => true
  | some (.accessor (some j) none false false),.throwing =>
    match user t j with
    | some ⟨none,.raise⟩ => true
    | _ => false
  | _,_ => false

inductive Own (t : World) (i : ObjectId) : Attribute → Prop where
  | undef : t.node i = some o → o.own matchKey = some (.data .undef false false false) →
      Own t i .undef
  | throwing : t.node i = some o → o.own matchKey = some (.accessor (some j) none false false) →
      user t j = some throwingBody → Own t i .throwing

theorem shape_sound (ok : shape t i attr = true) : Own t i attr := by
  unfold shape at ok
  cases hit : t.node i with
  | none => rw [hit] at ok;cases ok
  | some o =>
    rw [hit] at ok
    dsimp only [Option.bind] at ok
    split at ok
    next found => exact .undef hit found
    next found =>
      split at ok
      next body => exact .throwing hit found body
      next => cases ok
    next => cases ok

theorem getter_throw (own : Own h i .throwing) :
    Get getter h i matchKey (.object i) 3 (raiseError h) ∧
    ∃ j, user h j = some throwingBody ∧
      StringScripts.call h (.object j) (.object i) [] = some (raiseError h) := by
  cases own with
  | throwing hit found body =>
    refine ⟨⟨_,.own hit found,.getter⟩,_,body,?_⟩
    rw [StringScripts.user_call body]
    rfl

theorem getter_preempts (own : Own h i .throwing) (slots : List ObjectId) :
    (ops slots).isRegExp h (.object i) =
      some (.throwValue (.object h.nodes.length),(h.allocate (proto 6)).2) :=
  StringScripts.match_throws (brand slots) (getter_throw own).1

theorem fallback (own : Own h i .undef) (slots : List ObjectId) :
    (ops slots).isRegExp h (.object i) = some (.normal (slots.contains i),h) := by
  cases own with
  | undef hit found => exact uses_brand ⟨_,.own hit found,.data⟩ slots

def patch (h : World) (i : ObjectId) : Option Attribute → Option World
  | none => some h
  | some attr => do
    let (.normal (.object j),t) ← define h i attr | none
    if i = j ∧ shape t i attr = true then return t else none

inductive Patched (h : World) (i : ObjectId) : Option Attribute → World → Prop where
  | same : Patched h i none h
  | set : Installed h i attr t → Own t i attr → Patched h i (some attr) t

theorem patched (ok : patch h i change = some t) : Patched h i change t := by
  cases change with
  | none => cases ok;exact .same
  | some attr =>
    obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next =>
      split at rest
      next success =>
        obtain ⟨rfl,shape⟩ := success
        cases rest
        exact .set (installed hit) (shape_sound shape)
      next => cases rest
    next => cases rest

end JsProof.Test262.StringRegExp
