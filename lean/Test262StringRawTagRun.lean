import Test262StringRawTagModel

/-! Execute the tag on each template object. A failed conversion,
out-of-budget call or unequal UTF-16 result cannot prove the check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.StringRawTag
open Objects
open Values (Text)
open TemplateValues (Literal)
open TemplateValues

def call (w : Template.State) (n : Nat) (r : Example) : Option Template.State := do
  let (i,t) ← Template.request w (site n) 1 r.literal.parts
  let (.normal s,_) ← Objects.StringRaw.invoke ops t.heap (.object i) r.literal.arguments 64 | none
  if s = r.expected then some t else none

def Called (w : Template.State) (n : Nat) (r : Example) (t : Template.State) : Prop :=
  Selected w ∧ ∃ i work, Captured w n r.literal i t ∧
    Objects.StringRaw.Executes ops t.heap (.object i) r.literal.arguments
      (.normal r.expected,t.heap) work ∧ work ≤ 64

theorem called (valid : Ready w n) (ok : call w n r = some t) :
    Called w n r t ∧ Ready t (n+1) := by
  obtain ⟨⟨i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  have request := (Template.request_iff valid.valid).mp made
  obtain ⟨⟨c,h⟩,exec,done⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | typeError | throwValue => cases done
  | normal s =>
    change (if s = r.expected then some u else none) = some t at done
    split at done
    · rename_i eq
      cases done
      subst s
      obtain ⟨work,ran,bound⟩ := Objects.StringRaw.invoke_iff.mp exec
      rw [raw_frame ran] at ran
      exact ⟨⟨valid.selected,i,work,captured valid request,ran,bound⟩,valid.next request⟩
    · cases done

def run (w : Template.State) (n : Nat) : Program → Option Template.State
  | [] => some w
  | r::rs => (call w n r).bind fun t => run t (n+1) rs

inductive Ran : Template.State → Nat → Program → Template.State → Prop where
  | done : Ran w n [] w
  | more : Called w n r t → Ran t (n+1) rs u → Ran w n (r::rs) u

theorem ran (valid : Ready w n) (ok : run w n p = some t) :
    Ran w n p t ∧ Ready t (n+p.length) := by
  induction p generalizing w n with
  | nil => cases ok; exact ⟨.done,valid⟩
  | cons r rs ih =>
    obtain ⟨u,exec,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨one,next⟩ := called valid exec
    obtain ⟨many,last⟩ := ih next rest
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ⟨.more one many,last⟩

def check (p : Program) := (run start 0 p).isSome

def Verified (p : Program) := ∃ t, Ran start 0 p t ∧ Ready t p.length

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases h : run start 0 p with
  | none => rw [h] at ok; cases ok
  | some t =>
    have actual := ran ready h
    rw [Nat.zero_add] at actual
    exact ⟨t,actual⟩

end JsProof.Test262.StringRawTag
