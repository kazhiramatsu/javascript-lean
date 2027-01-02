import JFlowChallenges

/-!
A direct gate for source contracts on a single BigInt. The Boolean
precondition test and its live witness cover each private helper too.
The postcondition can describe a JavaScript error.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.CallPolicy
open JsProof.Flow JsProof.Flow.Conditions
open Frames Integers CallArguments Assembly Obligations
variable {m ds : Module} {cs : Contracts} {fn : Flow.Decl} {i n : Nat}
  {c : Flow.Contract} {s : World} {r : Val} {input : InputsByName}
  {args extra : List Val} {need : Prop}

structure Unary where
  name : String
  accepts : Int → Bool
  answer : Int → Reply
  sample : Int
  live : accepts sample = true

namespace Unary

def spec (u : Unary) : Flow.Contract :=
  single u.name big (fun x => u.accepts x = true) u.answer

def test (u : Unary) (_ : Heap) (_ : Val) : List Val → Bool
  | [.primitive (.big x)] => u.accepts x
  | _ => false

theorem test_iff (u : Unary) {h : Heap} {r : Val} {args : List Val} :
    u.test h r args = true ↔ u.spec.pre h r args := by
  constructor
  · intro yes
    unfold test at yes
    split at yes
    · exact ⟨_,rfl,yes⟩
    · cases yes
  · rintro ⟨x,rfl,yes⟩
    exact yes

def gate (u : Unary) : Gate := ⟨u.spec,u.test,fun _ _ _ => u.test_iff⟩

theorem gate_live (u : Unary) : u.gate.spec.live m :=
  single_live (x := u.sample) trivial u.live

def contracts (us : List Unary) := (us.map gate).map Gate.spec

theorem complete (us : List Unary) : ∀ c ∈ contracts us, c.live m := by
  induction us with
  | nil => intro c mem; cases mem
  | cons u us ih =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact u.gate_live
    · exact ih _ rest

end Unary

end JsProof.JSCert.FlowBridge.CallPolicy
