import Test262StringLoanChecks
import Test262StringBuild

/-! Observe the full concat call. The output contains one text event
for the receiver and one for every argument. Repeated references are
converted each time and the resulting primitive is representable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringConcat
open Objects
open Values (Datum Text)
open StringScripts (World State proto)
open StringMethodLoan (Site)
open StringCoercion (Frame Call)
open StringSplitOrder (ops)
open StringBuild (capacity)

def site : Site := ⟨PrimitiveHome.key "concat",23⟩
def callSite : Site := ⟨PrimitiveHome.key "call",25⟩

def initial : World :=
  let data := StringScripts.boxPrototype 13 [(site.key,BoxedBrand.link site.id)]
  let h := StringScripts.initial.setNode StringCalls.origin data
  let functionPrototype := proto 0 [(callSite.key,BoxedBrand.link callSite.id)]
  {h with nodes := h.nodes ++ [proto 24,functionPrototype,{}]}

theorem intrinsic :
    StringBuild.Listed .concat ∧
    StringMethodLoan.Resolved site initial (.object StringCalls.origin) initial ∧
    StringMethodLoan.Resolved callSite initial site.value initial :=
  ⟨StringBuild.specified _,StringMethodLoan.resolved rfl,StringMethodLoan.resolved rfl⟩

abbrev method := Strings.Build.Method.concat

def evaluate : StringLoan.Evaluator := fun f c => do
  let (r,vs,h) ← StringCoercion.resolve site f.heap c
  let ⟨.value s,u,_⟩ ← method.run capacity (ops f.methods) h r vs | none
  return (.text s,u)

def Answer (f : Frame) (c : Call) (d : Datum) (u : World) :=
  ∃ r vs h s t result events,
    StringCoercion.Ready site f.heap c r vs h ∧
    Strings.nullish r = false ∧
    Strings.toText (ops f.methods) h r = some (.normal s,t) ∧
    Strings.Build.Appends (ops f.methods) capacity t s vs result u events ∧
    Strings.Build.Execution (ops f.methods) h (method.recipe capacity r vs)
      ⟨.value result,u,.text r (.normal s) :: events⟩ ∧
    d = .text result ∧ Text.Representable result ∧ events.length = c.args.length

theorem arity (steps : StringCalls.Arguments xs h vs t) : vs.length = xs.length := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem correct : StringLoan.Correct evaluate Answer := by
  intro f c d u hit
  obtain ⟨⟨r,vs,h⟩,args,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next result z all =>
    cases done
    have start := StringCoercion.ready args
    obtain ⟨valid,s,t,events,converted,next,eq⟩ := Strings.Build.receiver_iff.mp ran
    have more := Strings.Build.concat_iff.mp next
    subst all
    refine ⟨r,vs,h,s,t,result,events,start,valid,converted,more,
      Strings.Build.run_iff.mp ran,rfl,Strings.Build.normal_text ran,?_⟩
    obtain ⟨_,_,_,_,actuals⟩ := start
    exact more.count.trans (arity actuals)
  next => cases done

abbrev Program := StringLoan.Program

def check (p : Program) := (StringLoan.run site initial evaluate p).isSome

def Verified (p : Program) :=
  StringBuild.Listed .concat ∧ StringLoan.Checked site initial Answer p

theorem verified {p : Program} (ok : check p = true) : Verified p :=
  ⟨intrinsic.1,StringLoan.checked correct ok⟩

end JsProof.Test262.StringConcat
