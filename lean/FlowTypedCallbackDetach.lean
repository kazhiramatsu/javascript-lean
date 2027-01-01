import FlowTypedCallbackChangeFile
import Test262TypedCallbackDetach

/-! Specialize the actual callback requests. The first invocation
detaches the buffer. Every later callback receives undefined, even
though the loop's initial length is retained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackDetachComposition
open TypedCallbackDetach
open TypedCallbackChange (Journal Memory arguments)
open TypedCallbackChangeComposition (Ran ran_iff Loop body)
open Objects.ArrayCallback (Event Trail)

theorem invocation {p : TypedCallbackDetach.Program} {out : Trail Journal} {e : Event}
    {call : Objects.ArrayCallback.Invocation} (loop : Loop p.task out)
    (seen : e ∈ out.events) (issued : e.call = some call) :
    ∃ h t : Memory, ∃ value i, arguments p.method call.args = some (value,i) ∧
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (body p.task call) h)
        (Flow.VM.start (.done (.normal (.primitive p.result))) t) ∧
      ((h.extra.calls = 0 ∧
        t.extra.steps = h.extra.steps ++ [.read i value,.detach]) ∨
       (h.extra.calls ≠ 0 ∧ value = .undef ∧
         t.extra.steps = h.extra.steps ++ [.read i value])) := by
  obtain ⟨h,answer,t,ran,bound⟩ := loop.issued seen issued
  obtain ⟨_,_,_,x,i,actions,r,args,computed,eq⟩ := bound false
  rcases detached (p := p) (i := i) computed with ⟨zero,shape⟩ | ⟨later,undef,shape⟩
  · cases shape; cases eq
    exact ⟨h,_,x,i,args,ran,.inl ⟨zero,rfl⟩⟩
  · cases shape; cases eq
    exact ⟨h,_,x,i,args,ran,.inr ⟨later,undef,rfl⟩⟩

def Passed (p : TypedCallbackDetach.Program) := Ran p.task

theorem passed_iff {p : TypedCallbackDetach.Program} :
    Passed p ↔ TypedCallbackDetach.Passed p :=
  ⟨fun ran => ⟨ran_iff.mp ran,fun _ _ _ _ => detached⟩,
   fun ok => ran_iff.mpr ok.1⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackDetach.Tokens}
    {p : TypedCallbackDetach.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackDetach.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackDetachComposition
