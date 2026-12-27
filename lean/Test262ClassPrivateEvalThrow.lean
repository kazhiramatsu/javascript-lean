import Test262ClassPrivateEvalMethod

/-!
A read of a non-existent public method followed by .call fails
before selecting any public method or running any direct eval. When
selection succeeds, a wrong-brand proof instead requires lexical
resolution and an absent private slot on the replacement receiver.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

def getCallBase : Fresh.V → Objects.Completion Unit
  | .primitive .undef | .primitive .null => .typeError
  | _ => .normal ()

def Missing (w : Fresh.World) (id : ObjectId) (name : String) : Prop :=
  ∃ key h, nameKey name = some key ∧
    Objects.Get Fresh.noCalls w.heap id key (.object id) w.heap.nodes.length (.normal .undef,h) ∧
    getCallBase .undef = .typeError

theorem missing {w id name} (ok : Fresh.getValue w id name = some .undef) :
    Missing w id name := by
  rw [Fresh.getValue] at ok
  obtain ⟨k,named,ok⟩ := splitBind ok
  obtain ⟨⟨result,next⟩,found,ok⟩ := splitBind ok
  cases result with
  | normal v =>
    cases ok
    exact ⟨k,next,named,get_iff.mpr found,rfl⟩
  | _ => cases ok

def Method.negative (m : Method) (p : Pair) (w : Fresh.World) (other : ObjectId) :
    Option Cause := do
  if m.called = m.name then
    let f ← m.select p w m.called
    let () ← (m.activation f other []).wrongBrand w
    return .brand
  let v ← Fresh.getValue w p.base m.called
  if v = .undef then some .undefinedCall else none

inductive Method.Negative (m : Method) (p : Pair) (w : Fresh.World) (other : ObjectId) :
    Cause → Prop where
  | brand : m.called = m.name → m.Selected p w m.called f →
      (m.activation f other []).Failed w → Negative m p w other .brand
  | undefinedCall : m.called ≠ m.name → Missing w p.base m.called →
      Negative m p w other .undefinedCall

theorem Method.failed {m : Method} {p w other cause}
    (ok : m.negative p w other = some cause) : m.Negative p w other cause := by
  rw [negative] at ok
  split at ok
  · rename_i same
    obtain ⟨f,chosen,ok⟩ := splitBind ok
    obtain ⟨⟨⟩,absent,ok⟩ := splitBind ok
    cases ok
    exact .brand same (selected chosen) (Activation.failed absent)
  · rename_i diff
    obtain ⟨value,observed,ok⟩ := splitBind ok
    change (if value = .undef then some Cause.undefinedCall else none) = some cause at ok
    split at ok
    · rename_i yes
      cases ok
      rw [yes] at observed
      exact .undefinedCall diff (missing observed)
    · cases ok

def Method.run (m : Method) : Option (List Event) := do
  let p ← m.prepare
  let next ← m.positive p
  let (id,after) ← receiver m.other.isStatic p.second next
  let why ← m.negative p after id
  return [.same m.expect m.expect,.caught why]

def Method.Passed (m : Method) (events : List Event) : Prop :=
  ∃ p next id after cause, m.Prepared p ∧ m.Positive p next ∧
    Receiver m.other.isStatic p.second next id after ∧ m.Negative p after id cause ∧
    events = [.same m.expect m.expect,.caught cause]

theorem Method.passed {m : Method} {events} (ok : m.run = some events) :
    m.Passed events := by
  rw [run] at ok
  obtain ⟨p,init,ok⟩ := splitBind ok
  obtain ⟨next,positive,ok⟩ := splitBind ok
  obtain ⟨⟨id,after⟩,made,ok⟩ := splitBind ok
  obtain ⟨cause,denied,ok⟩ := splitBind ok
  cases ok
  exact ⟨p,next,id,after,cause,prepared init,passed_positive positive,supplied made,
    failed denied,rfl⟩

theorem Method.Passed.misspelled {m : Method} {events} (ok : m.Passed events)
    (diff : m.called ≠ m.name) :
    events = [.same m.expect m.expect,.caught .undefinedCall] ∧
      ∃ p next id after, m.Prepared p ∧ m.Positive p next ∧
        Receiver m.other.isStatic p.second next id after ∧ Missing after p.base m.called := by
  obtain ⟨p,next,id,after,_,pair,read,new,kind,order⟩ := ok
  cases kind with
  | brand same _ _ => exact False.elim (diff same)
  | undefinedCall _ failed =>
    exact ⟨order,p,next,id,after,pair,read,new,failed⟩
end JsProof.Test262.Classes.PrivateEval
