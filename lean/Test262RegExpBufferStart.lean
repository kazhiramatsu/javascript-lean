import Test262RegExpBufferStartRun
import Test262IteratorFragments

/-! Exact source decomposition at mandatory line feeds. Leaves are
nonempty complete statements. The checked declaration state at each leaf
is the only allowed incoming state for the next leaf. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpBufferStart
open Objects RegExpBuffer
open Values (Text Number)
open RegExpBufferCall (Built Called Observation verify recognize holder)

inductive Reads : String → Program → Prop where
  | leaf : RegExpArrowScan.first s = some ts → parse ts = some p → Reads s p
  | join : Reads s p → Reads t q → Reads (s ++ ("\n" ++ t)) (p ++ q)

def Segment (s : String) (x y : Scope) :=
  ∃ p, Reads s p ∧ Verified x p y

def validate (s : String) (x : Scope) : Option Scope := do
  let ts ← RegExpArrowScan.first s
  let p ← parse ts
  execute x p

theorem checked (s : String) (x y : Scope)
    (ok : validate s x = some y) : Segment s x y := by
  obtain ⟨ts,tokens,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,parsed,ran⟩ := Assign.bind_some_iff.mp last
  exact ⟨p,.leaf tokens parsed,verified ran⟩

theorem combine (s t full : String) (x y z : Scope)
    (first : Segment s x y) (second : Segment t y z)
    (exactText : IteratorFragments.concat s ("\n" ++ t) = full) : Segment full x z := by
  obtain ⟨p,ps,hp⟩ := first
  obtain ⟨q,qs,hq⟩ := second
  rw [← exactText]
  exact ⟨_,.join ps qs,hp.append hq⟩

def Entire (body : String) := ∃ state, Segment body false state

theorem complete (body : String) (final : Scope)
    (steps : Segment body false final) : Entire body := ⟨final,steps⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Entire body

theorem pass {src header body : String}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (valid : Entire body) : ∀ strict, Pass strict (script strict src) :=
  fun strict => ⟨header,body,congrArg (script strict) bind,comment,valid⟩

end JsProof.Test262.RegExpBufferStart
