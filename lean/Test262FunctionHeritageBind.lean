import Test262FunctionHeritageWorld

/-! Both assignments resolve the widget reference in evaluation order. For a prototype assignment the child reference is acquired before the parent constructor runs. The parent has an empty body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

open FunctionNew.Base (construct Constructed construct_iff)

def assignFn (h : Store) (kind : Which) : Option Store := do
  let i ← project h container (key "widget")
  put h i (key kind.title) kind.id

def Installed (h : Store) (kind : Which) (t : Store) :=
  ∃ i, Picked h container (key "widget") i ∧ Written h i (key kind.title) kind.id t

theorem installed {h kind t} (hit : assignFn h kind = some t) : Installed h kind t := by
  obtain ⟨i,a,b⟩ := unpack hit
  exact ⟨i,picked a,written b⟩

def emptyBody : FunctionNew.Base.Body Unit := fun _ h => some (.normal .undef,h)

def link (h : Store) (enabled : Bool) : Option Store := do
  if !enabled then return h
  let sub ← locate h .child
  guard (decide (sub = subFn))
  let base ← locate h .base
  guard (decide (base = baseFn))
  let (.normal (.object receiver),u) ← construct FunctionSurface.call emptyBody root base 4 h
    | none
  put u sub (key "prototype") receiver

def Linked (h : Store) (enabled : Bool) (t : Store) : Prop :=
  if enabled then Located h .child subFn ∧ Located h .base baseFn ∧
    ∃ i u, Constructed FunctionSurface.call emptyBody root baseFn 4 h (.normal (.object i),u) ∧
      Written u subFn (key "prototype") i t
  else t = h

theorem linked {h enabled t} (hit : link h enabled = some t) : Linked h enabled t := by
  cases enabled with
  | false => cases hit; rfl
  | true =>
    unfold link at hit
    obtain ⟨sub,a,r⟩ := unpack hit
    obtain ⟨_,b,r⟩ := unpack r
    obtain ⟨base,c,r⟩ := unpack r
    obtain ⟨_,d,r⟩ := unpack r
    obtain ⟨⟨reply,u⟩,e,r⟩ := unpack r
    have ab : sub = subFn := of_decide_eq_true (GeneratorMeta.guarded b)
    have cd : base = baseFn := of_decide_eq_true (GeneratorMeta.guarded d)
    subst sub base
    cases reply with
    | normal val =>
      cases val with
      | object i => exact ⟨located a,located c,i,u,construct_iff.mp e,written r⟩
      | _ => cases r
    | _ => cases r

end JsProof.Test262.FunctionHeritage
