import Test262StringMember
import Test262StringCaught

/-! A literal with a final data property initialized from an intrinsic.
The call reads that property through the newly bound object. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringOwnMethod
open Objects
open StringScripts (World proto)
open StringCalls (Method Input remember)
open StringCoercion (Frame)

structure Program where
  name : String
  properties : List StringMember.Property
  method : Method
  args : List Input
  guard : StringCaught.Guard
  deriving Lean.ToExpr

def Program.fields (p : Program) :=
  p.properties ++ [⟨p.method.key,.intrinsic p.method⟩]

def Program.initial (p : Program) : World :=
  remember p.name .undef (remember p.guard.result .undef StringCalls.initial)

def prepare (p : Program) : Option Frame := do
  let (i,h) := p.initial.allocate (proto 0)
  let t ← StringMember.steps .literal i ⟨h,[]⟩ p.fields
  return ⟨remember p.name (.object i) t.heap,t.methods⟩

def Prepared (p : Program) (f : Frame) :=
  ∃ i h t, p.initial.allocate (proto 0) = (i,h) ∧ p.initial.node i = none ∧
    StringMember.Steps .literal i ⟨h,[]⟩ p.fields t ∧
    f = ⟨remember p.name (.object i) t.heap,t.methods⟩ ∧ f.heap.extra.read p.name = some (.object i)

theorem prepared (ok : prepare p = some f) : Prepared p f := by
  obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,_,t,rfl,p.initial.allocate_fresh (proto 0),StringMember.stepped hit,rfl,
    StringCast.read_back ⟨t.heap,[]⟩ _ _⟩

def check (p : Program) :=
  match prepare p with
  | none => false
  | some f => StringCaught.check p.method (StringCaught.call p.name p.args) f p.guard

def Verified (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
  ∃ f, Prepared p f ∧ StringCaught.Caught m (StringCaught.call p.name p.args) f p.guard

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next hit => exact ⟨StringCalls.specified _,_,prepared hit,StringCaught.caught ok⟩

end JsProof.Test262.StringOwnMethod
