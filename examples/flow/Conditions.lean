import FlowInput

/-!
Every JavaScript value, including an object identity or a symbol, can
be the argument. The first two calls return it. The last call throws
it because the abrupt finally clause replaces the pending return.
The normal finally clause allocates one object even though the
return expression has already been evaluated.
-/
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace UserProof
open JsProof.Flow FlowInput

def fresh (h : Heap) : Heap := (h.allocate {prototype := some 0}).2

def spec (name : String) (reply : Val → Reply) (effect : Heap → Heap) : Contract where
  name := name
  pre _ _ args := ∃ x, args = [x]
  post h _ args out last := last = effect h ∧ ∃ x, args = [x] ∧ out = reply x

def contracts : Contracts := [
  spec "relay" .ok fresh, spec "through" .ok fresh, spec "failed" (fun x => .error (.throwValue x)) id]

theorem live {name reply effect} : (spec name reply effect).live program := by
  apply Contract.witness (c := spec name reply effect) (args := [.undef]) _ ⟨_,rfl⟩
  intro v mem
  cases List.mem_singleton.mp mem
  trivial

abbrev inner := program[1]'(by decide +kernel)

theorem through : Satisfies program contracts inner (spec "through" .ok fresh) := by
  refine ⟨rfl,live,Conditions.body_iff.mp ?_⟩
  apply Conditions.bounded 0
  rintro h receiver _ ⟨x,rfl⟩
  exact ⟨rfl,x,rfl,rfl⟩

theorem checked : Verified program contracts := by
  apply Conditions.verified.mp
  refine ⟨(by intro h; cases h),(by decide +kernel),rfl,live,?_,
    rfl,live,Conditions.body_iff.mpr through.body,rfl,live,?_,trivial⟩
  · apply Conditions.with_summary (Conditions.defer_sound _)
    rintro h receiver _ ⟨x,rfl⟩
    apply Conditions.call (id := 2) (args := [x]) (r := .undef) through rfl rfl
    · exact ⟨x,rfl⟩
    · rintro out t ⟨same,v,eq,value⟩ frames recv
      cases List.cons.inj eq |>.1
      subst out
      exact ⟨same,x,rfl,rfl⟩
  · apply Conditions.bounded 0
    rintro h receiver _ ⟨x,rfl⟩
    exact ⟨rfl,x,rfl,rfl⟩

end UserProof
