import Test262RegExpBufferTableScript
import Test262IteratorFragments

/-! Exact source decomposition at mandatory line feeds. Leaves are
nonempty complete statements. The checked final table at each leaf
is the only allowed incoming table for the next leaf. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferTable
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

inductive Reads : String → Program → Prop where
  | leaf : RegExpArrowScan.first s = some ts → parse ts = some p → Reads s p
  | join : Reads s p → Reads t q → Reads (s ++ ("\n" ++ t)) (p ++ q)

def Segment (a : Anchor) (s : String) (x y : Scope) :=
  ∃ p, Reads s p ∧ Verified a x p y

def validate (a : Anchor) (s : String) (x : Scope) : Option Scope := do
  let ts ← RegExpArrowScan.first s
  let p ← parse ts
  execute a x p

theorem checked (a : Anchor) (s : String) (x y : Scope)
    (ok : validate a s x = some y) : Segment a s x y := by
  obtain ⟨ts,tokens,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,parsed,ran⟩ := Assign.bind_some_iff.mp last
  exact ⟨p,.leaf tokens parsed,verified ran⟩

theorem combine (a : Anchor) (s t full : String) (x y z : Scope)
    (first : Segment a s x y) (second : Segment a t y z)
    (exactText : IteratorFragments.concat s ("\n" ++ t) = full) : Segment a full x z := by
  obtain ⟨p,ps,hp⟩ := first
  obtain ⟨q,qs,hq⟩ := second
  rw [← exactText]
  exact ⟨_,.join ps qs,hp.append hq⟩

def Entire (a : Anchor) (body : String) := ∃ state, Segment a body none state

theorem complete (a : Anchor) (body : String) (final : Scope)
    (steps : Segment a body none final) : Entire a body := ⟨final,steps⟩

def Pass (a : Anchor) (strict : Bool) (effective : String) : Prop :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Entire a body

theorem pass {src header body : String} {a : Anchor}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (valid : Entire a body) : ∀ strict, Pass a strict (script strict src) :=
  fun strict => ⟨header,body,congrArg (script strict) bind,comment,valid⟩

end JsProof.Test262.RegExpBufferTable
