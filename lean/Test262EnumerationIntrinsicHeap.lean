import Test262EnumerationIntrinsicRealm
import ObjectGlobalBinding

set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic
open Objects
open DescriptorScripts (V)
open BoundInvocation (key)
open DynamicFunction (globalId)
open Values (Text)

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get invoke h i k (.object i) 3 | none
  return v

def Reads (h : World) (i : ObjectId) (k : Key) (v : V) :=
  Get invoke h i k (.object i) 3 (.normal v,h)

theorem cannot_return {i r args h v t} :
    invoke i r args h ≠ (.normal v,t) := by
  dsimp only [invoke]
  split <;> intro eq <;> cases eq

theorem reads {h i k v} (ok : read h i k = some v) : Reads h i k v := by
  obtain ⟨⟨q,t⟩,got,done⟩ := Assign.bind_some_iff.mp ok
  cases q with
  | normal =>
    cases done
    obtain ⟨slot,step,seen⟩ := get_iff.mpr got
    have stable : ∀ d out, Read invoke h (.object i) d out → out = (.normal v,t) → t = h := by
      intro d out r
      cases r with
      | getter => intro eq; exact False.elim (cannot_return eq)
      | _ => intro eq; cases eq; rfl
    cases stable _ _ seen rfl
    exact ⟨slot,step,seen⟩
  | _ => cases done

def write (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set invoke h i k v (.object i) 3 | none
  return t

theorem writes {h i k v t} (ok : write h i k v = some t) :
    Set invoke h i k v (.object i) 3 (.normal true,t) := by
  obtain ⟨⟨q,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  cases q with
  | normal b => cases b <;> cases rest; exact set_iff.mpr ran
  | _ => cases rest

def objectKey := key "Object"

def resolve (h : World) (m : Method) : Option V := do
  let .object i ← read h globalId objectKey | none
  read h i (key m.name)

def Resolved (h : World) (m : Method) (v : V) : Prop :=
  ∃ i, Reads h globalId objectKey (.object i) ∧ Reads h i (key m.name) v

theorem resolved {h m v} (ok : resolve h m = some v) : Resolved h m v := by
  obtain ⟨x,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases x with
  | object i => exact ⟨i,reads first,reads rest⟩
  | _ => cases rest

theorem builtin (m : Method) : Resolved initial m (.object m.index) := by
  apply resolved
  cases m <;> rfl

inductive Origin where
  | top
  | dynamic (src : Text)
  deriving Repr, Lean.ToExpr

def literal (src : Text) : DynamicFunction.Builder :=
  ⟨.call,[⟨.constant (.primitive (.literal (.text src))),[]⟩]⟩

def capture : Origin → Option ObjectId
  | .top => some globalId
  | .dynamic src => do
    let (.created f,s) ← DynamicFunction.construct DynamicFunction.allow ⟨[],[]⟩ (literal src)
      | none
    let (.ok (.global i),_) ← DynamicFunction.invoke f s [] | none
    guard (i == globalId)
    return i

def Captures : Origin → ObjectId → Prop
  | .top,i => ∀ strict, (TopLevel.Goal.script strict).thisValue globalId = .object i
  | .dynamic src,i => i = globalId ∧ ∃ f s t,
    DynamicFunction.Created ⟨[],[]⟩ (literal src) (.created f) s ∧
    DynamicFunction.Called f s [] (.global i) t

theorem captured {origin i} (ok : capture origin = some i) : Captures origin i := by
  cases origin with
  | top => cases ok; exact fun _ => rfl
  | dynamic src =>
    obtain ⟨⟨out,s⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | created f =>
      obtain ⟨⟨q,t⟩,called,remaining⟩ := Assign.bind_some_iff.mp rest
      cases q with
      | ok r =>
        cases r with
        | global j =>
          obtain ⟨eq,done⟩ := DescriptorScripts.guard_then.mp remaining
          cases done
          exact ⟨Nat.eq_of_beq_eq_true eq,f,s,t,DynamicFunction.construct_iff.mp created,
            DynamicFunction.invoke_iff.mp called⟩
        | value => cases remaining
      | abrupt => cases remaining
    | _ => cases rest

end JsProof.Test262.EnumerationIntrinsic
