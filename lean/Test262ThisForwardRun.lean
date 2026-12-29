import Test262ThisForwardClient

/-!
Successful execution records both the caller's this and the target's this, the argument supplied to the target, the value returned and the final heap. Equality of global environments, actual arguments and callee strictness suffices to prove equal target frames for different invocation forms and callers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisForward
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V)
open FunctionThis (initial target enter arrayArgs box global proto wrapperProto)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

structure ResultFrame where
  caller : V
  supplied : V
  receiver : V
  returned : V
  heap : Store

def run (strict : Bool) (p : Program) : Option ResultFrame := do
  let s := setup p.seed
  let (caller,t) ← origin strict p.site s.heap
  let actual ← supplied s caller p.request
  let (.normal receiver,u) ← dispatch (p.effective strict) t actual p.request.method | none
  let result ← p.code.eval s receiver
  let .true ← compare s result p.probe | none
  pure ⟨caller,actual,receiver,result,u⟩

structure Runs (strict : Bool) (p : Program) (out : ResultFrame) : Prop where
  wrapper : p.site.self strict = out.caller
  argument : supplied (setup p.seed) out.caller p.request = some out.supplied
  bound : Frame (p.effective strict) (setup p.seed).heap out.supplied out.receiver out.heap
  evaluated : p.code.eval (setup p.seed) out.receiver = some out.returned
  checked : accepts (setup p.seed) out.returned p.probe

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  dsimp only [run]
  rw [entered]
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,call,ok⟩ := unpack ok
    cases call
    obtain ⟨actual,read,ok⟩ := unpack ok
    obtain ⟨⟨completion,t⟩,enterFrame,ok⟩ := unpack ok
    cases completion with
    | normal v =>
      obtain ⟨result,ev,ok⟩ := unpack ok
      obtain ⟨b,chk,last⟩ := unpack ok
      cases b <;> cases last
      exact ⟨rfl,read,dispatch_iff.mp enterFrame,ev,(compare_iff _).mp chk⟩
    | _ => cases ok
  · intro ok
    obtain ⟨caller,actual,v,result,t⟩ := out
    obtain ⟨eq,read,bound,ev,chk⟩ := ok
    dsimp only at eq read bound ev chk
    subst caller
    exact repack rfl (repack read (repack (dispatch_iff.mpr bound)
      (repack ev (repack ((compare_iff _).mpr chk) rfl))))

theorem Runs.unique (a : Runs strict p x) (b : Runs strict p y) : x = y :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Runs.exact_frame (ok : Runs strict p out) (effective : p.effective strict = true) :
    out.receiver = out.supplied ∧ out.heap = (setup p.seed).heap := by
  have call := ok.bound
  rw [effective] at call
  have same := call.unique (dispatch_iff.mp (literal .call _ _))
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

theorem Runs.substituted (ok : Runs strict p out) (effective : p.effective strict = false)
    (absent : out.supplied = .undef ∨ out.supplied = .primitive .null) :
    out.receiver = root ∧ out.heap = (setup p.seed).heap := by
  have call := ok.bound
  rw [effective] at call
  have same := call.unique (dispatch_iff.mp (nullish .call _ absent))
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

theorem Runs.preserved (ok : Runs strict p out) (obj : out.supplied = .object i) :
    out.receiver = .object i ∧ out.heap = (setup p.seed).heap := by
  have call := ok.bound
  rw [obj] at call
  have same := call.unique (dispatch_iff.mp (object .call _ _ _))
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

theorem Runs.across_callers (left : Runs a p x) (right : Runs b q y)
    (home : p.seed = q.seed) (mode : p.effective a = q.effective b)
    (same : x.supplied = y.supplied) :
    x.receiver = y.receiver ∧ x.heap = y.heap := by
  have one := left.bound
  rw [home,mode,same] at one
  have result := one.unique right.bound
  exact ⟨congrArg Prod.fst result,congrArg Prod.snd result⟩

theorem Runs.checked_true (ok : Runs strict p out) (bare : p.probe = .checkTrue) :
    out.returned = flag true := by
  have done := ok.checked
  rw [bare] at done
  exact done

end JsProof.Test262.ThisForward
