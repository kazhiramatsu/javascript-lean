import FlowTypedAnswerBoolUnshift
import FlowTypedStorageGetter

/-! Distinguish an ordinary dense loop from the special empty-unshift
case. The latter compares the captured ordinary length, each callback
answer and the final typed length read through the prototype. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerBoolComposition
open TypedAnswerBool
open Objects.ArrayCallback (indexValue)
open Objects.ArrayEnds (insert)
open Objects.ArrayEnds.Unchanged (Returned)
open Flow.Linear (Code machine effect require fetch)
open DataViewFlow (Trace)
open Flow (Runs)
variable {p : TypedAnswerBool.Program} {h : Objects.Heap Unit} {i n : Nat}
open Objects.ArrayCallback.Dense (ops request events)
open Flow.Callback.Profile (execute)
open TypedCtorNewComposition (acquire)
open TypedAnswerComposition (Input response response_eq made_iff)
open TypedCtorNew (Source)

def Lengths (p : TypedAnswerBool.Program) :=
  p.n = p.rows.length ∧ p.count = p.n ∧
  TypedIntrinsic.Read noCall p.outer 0 Objects.Assign.lengthKey 1 (.normal (indexValue p.n)) p.outer ∧
  Unshift p.outer 0 p.rows.length ∧
  (∀ i args, Flow.Linear.Query.eval (response i args (p.trial .undef).body) =
    some (insert 0 p.rows.length 0 []).answer) ∧
  ∀ e f le mem, (Trace (acquire e (.count p.n)) () () () ∧ Input (.count p.n) e f le mem) →
    let q := ((Source.count p.n).sample e).request
    TypedStorage.Returned (q.layout e f) (.live (q.capacity e)) .length
      (TypedArrayBrands.number p.count)

theorem lengths_iff : Lengths p ↔ LengthReads p := by
  rw [Lengths,TypedIntrinsic.trace_iff,Objects.get_iff,unshift_iff]
  constructor
  · rintro ⟨size,count,initial,unchanged,answer,get⟩
    refine ⟨size,count,initial,unchanged,?_,fun e f le mem made =>
      TypedStorage.returned_iff.mp (get e f le mem (made_iff.mpr made))⟩
    intro i args; rw [← response_eq]; exact answer i args
  · intro old
    refine ⟨old.input,old.count,old.before,old.unshift,?_,fun e f le mem setup =>
      TypedStorage.returned_iff.mpr (old.after e f le mem (made_iff.mp setup))⟩
    intro i args; rw [response_eq]; exact old.returns i args

def Loop (p : TypedAnswerBool.Program) :=
  let action := ops noCall 1 p.accept
  Flow.VM.Trace (Flow.Callback.Profile.machine action).expand
    (Flow.VM.start (execute action (request 0 1)) ⟨p.outer,[]⟩)
    (Flow.VM.start (.done (.ok .undef)) ⟨p.outer,(events 0 1 0 p.rows).reverse⟩)

theorem loop_iff : Loop p ↔
    Objects.ArrayCallback.Executes (ops noCall 1 p.accept) p.outer (request 0 1)
      ⟨.normal .undef,p.outer,events 0 1 0 p.rows⟩ :=
  Flow.VM.execution_iff.trans (@Flow.Callback.Profile.executes_iff Unit (ops noCall 1 p.accept)
    (request 0 1) p.outer ⟨.normal .undef,p.outer,events 0 1 0 p.rows⟩)

def Checked (p : TypedAnswerBool.Program) :=
  TypedAnswerComposition.Checked p.core ∧ (p.shape ≠ .unchanged → Loop p) ∧
    (p.shape = .unchanged → Lengths p)

theorem checked_iff : Checked p ↔ TypedAnswerBool.Passed p := by
  rw [Checked,TypedAnswerComposition.checked_iff]
  exact ⟨fun ⟨core,steps,measure⟩ =>
    ⟨core,fun h => loop_iff.mp (steps h),fun h => lengths_iff.mp (measure h)⟩,
    fun old => ⟨old.typed,fun h => loop_iff.mpr (old.each h),fun h => lengths_iff.mpr (old.exact h)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedAnswerBool.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedAnswerBool.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedAnswerBoolComposition
