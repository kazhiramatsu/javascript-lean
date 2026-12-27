import Test262StringForm
import Test262StringMutation
import Test262StringMethodLoan

/-! A shared intrinsic route for member calls and explicit receivers.
String.prototype.trim and Function.prototype.call have distinct identities.
Looking up a method on a primitive keeps that primitive as Receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringTrim
open Objects
open Objects.Strings (Form)
open PrimitiveHome (key)
open StringScripts (World getter proto)
open StringMethodLoan (Site Resolved)

def method := Form.trim .both
def trim : Site := ⟨key method.name,37⟩
def call : Site := ⟨key "call",38⟩
def toStringMethod : Site := ⟨Conversion.toStringKey,15⟩

def initial : World :=
  let s := StringCreation.prototype.put trim.key (BoxedBrand.link trim.id)
  let f := proto 0 [(call.key,BoxedBrand.link call.id)]
  let h := (StringCreation.initial.setNode 13 s).setNode 34 f
  {h with nodes := h.nodes ++ [proto 34,proto 34]}

theorem intrinsic :
    Properties.Method.mk ["String","prototype"] method.name method.name 0 ∈
    Properties.standard "String" := StringForm.specified method

def locate (m : Site) (h : World) (r : Objects.Value) : Option World := do
  let (.normal fn,t) ← m.lookup h r | none
  guard (fn = m.value)
  return t

theorem located {m : Site} (ok : locate m h r = some t) : Resolved m h r t := by
  obtain ⟨⟨c,u⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | throwValue | typeError => cases rest
  | normal fn =>
    by_cases hit : fn = m.value
    · simp only [guard,hit,ite_true] at rest
      cases rest
      exact StringMethodLoan.resolved (hit ▸ found)
    · simp only [guard,hit,ite_false] at rest
      cases rest

def loan (h : World) : Option World := do
  let (.object 13,u) ← StringMutation.reference h .prototype | none
  let w ← locate trim u (.object 13)
  locate call w trim.value

def Loan (h t : World) :=
  ∃ i u v w, Get getter h 36 (key "String") (.object 36) 3 (.normal (.object i),u) ∧
    Get getter u i (key "prototype") (.object i) 3 (.normal (.object 13),v) ∧
    Resolved trim v (.object 13) w ∧ Resolved call w trim.value t

theorem loaned (ok : loan h = some t) : Loan h t := by
  obtain ⟨⟨receiver,v⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next z eq =>
    cases eq
    obtain ⟨i,u,first,second⟩ := StringMutation.prototype_reads read
    obtain ⟨w,lookup,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨i,u,v,w,first,second,located lookup,located last⟩
  next => cases rest

theorem original : Loan initial initial := loaned rfl

end JsProof.Test262.StringTrim
