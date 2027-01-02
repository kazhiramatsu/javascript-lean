import FlowClassStringScopeDeclare
import FlowClassStringCodesShared

/-! The property lookup checks the intrinsic before evaluating any
    arguments. A method transfer changes the heap only, so subsequent
    conversion hooks continue to use the table built during setup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCoercion.ScopeFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open StringMethodLoan (Site)
open StringMethodLoan.LoanFlow (register register_iff borrow borrow_iff resolve_iff)
open StringCalls (Target remember)
open StringCalls.ArgumentFlow (input input_effect)
open StringSplitOrder.OrderFlow (source source_iff)
open StringScripts (World)
open StringScripts.StringFlow (V)

def transfer (s : Site) : Option Target → Code Unit
  | none => .done ()
  | some dest => heap.embed (borrow s dest)

theorem transfer_iff {s dest f u} :
    Runs machine (transfer s dest) f () u ↔
      Installed s f.heap dest u.heap ∧ u.methods = f.methods := by
  cases dest with
  | none =>
    constructor
    · intro ran; cases ran; exact ⟨.skip,rfl⟩
    rcases f with ⟨h,ms⟩
    rcases u with ⟨t,ns⟩
    rintro ⟨found,rfl⟩
    cases found
    exact .done
  | some dest =>
    rw [transfer,heap.frame]
    constructor
    · rintro ⟨t,hit,rfl⟩
      exact ⟨.transfer (borrow_iff.mp hit),rfl⟩
    rintro ⟨done,same⟩
    cases done with
    | transfer step =>
      exact ⟨_,borrow_iff.mpr step,congrArg (Frame.mk u.heap) same.symm⟩

def setup (ds : List Decl) (s : Site) (dest : Option Target) : Code Unit :=
  (declarations ds).bind fun _ => transfer s dest

theorem setup_iff {ds s dest f u} :
    Runs machine (setup ds s dest) f () u ↔
      ∃ t, Prepared f ds t ∧ Installed s t.heap dest u.heap ∧ u.methods = t.methods := by
  rw [setup,Runs.bind_iff]
  constructor
  · rintro ⟨_,t,first,last⟩
    exact ⟨t,declarations_iff.mp first,transfer_iff.mp last⟩
  rintro ⟨t,first,last⟩
  exact ⟨(),t,declarations_iff.mpr first,transfer_iff.mpr last⟩

def arguments (s : Site) (c : Call) : Flow.Linear.Code World (V × List V) :=
  (input c.base).bind fun r =>
    (StringMethodLoan.LoanFlow.resolve s r).bind fun _ =>
      (Flow.Events.compile input c.args).bind fun vs => .done (r,vs)

theorem arguments_iff {s c h r vs t} :
    Runs machine (arguments s c) h (r,vs) t ↔ Ready s h c r vs t := by
  rw [arguments,Flow.Linear.joined]
  constructor
  · rintro ⟨x,u,first,rest⟩
    obtain ⟨_,v,get,args⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,values,done⟩ := Runs.bind_iff.mp args
    cases done
    rw [input_effect] at first
    exact ⟨u,v,first,resolve_iff.mp get,StringCodes.CodesFlow.inputs_iff.mp values⟩
  rintro ⟨u,v,first,get,values⟩
  exact ⟨r,u,(input_effect ..).trans first,.bind (resolve_iff.mpr get)
    (.bind (StringCodes.CodesFlow.inputs_iff.mpr values) .done)⟩

end JsProof.Test262.StringCoercion.ScopeFlow
