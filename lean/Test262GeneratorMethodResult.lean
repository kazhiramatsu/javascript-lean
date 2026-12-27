import Test262GeneratorMethodResume

/-!
A reply's own data properties are observed on the state produced by
the next request. Inline .next() expressions perform a fresh request
for every evaluation, including those in assertion operands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

inductive Event where
  | next (sent : V) (result : Completion)
  | same (left right : V)
  | own
  | caught
  deriving Repr

def Delivery.event (d : Delivery) := Event.next d.argument d.result

structure Answer (α : Type) where
  value : α
  memory : Memory
  events : List Event := []
  deriving Repr

def normal (h : Memory) (n : Next) : Option (Answer Reply) := do
  let d ← n.invoke h
  let .normal result := d.result | none
  return ⟨result,d.memory,[d.event]⟩

theorem normal_sound {h n r} (ok : normal h n = some r) :
    ∃ v, Invoked h n ⟨v,.normal r.value,r.memory⟩ ∧
      r.events = [.next v (.normal r.value)] := by
  rw [normal] at ok
  obtain ⟨⟨v,status,t⟩,ran,ok⟩ := Defaults.splitBind ok
  cases status <;> cases ok
  exact ⟨v,Next.invoked ran,rfl⟩

def Initial.eval (h : Memory) : Initial → Option (Answer Slot)
  | .object => some ⟨.data (.object h.nextId),{h with nextId := h.nextId+1},[]⟩
  | .constant v => some ⟨.data (.primitive v),h,[]⟩
  | .start c => do return ⟨.iterator (← c.start h),h,[]⟩
  | .resume n => do
    let d ← normal h n
    return ⟨.reply d.value,d.memory,d.events⟩

inductive Initialized (h : Memory) : Initial → Answer Slot → Prop where
  | object : Initialized h .object ⟨.data (.object h.nextId),{h with nextId := h.nextId+1},[]⟩
  | constant : Initialized h (.constant v) ⟨.data (.primitive v),h,[]⟩
  | start : Call.start h c = some (.suspendedStart f) →
      Initialized h (.start c) ⟨.iterator (.suspendedStart f),h,[]⟩
  | resume : Invoked h n ⟨v,.normal r,t⟩ →
      Initialized h (.resume n) ⟨.reply r,t,[.next v (.normal r)]⟩

theorem Initial.eval_sound {h e r} (ok : Initial.eval h e = some r) : Initialized h e r := by
  cases e with
  | object => cases ok; exact .object
  | constant => cases ok; exact .constant
  | start =>
    rw [Initial.eval] at ok
    obtain ⟨state,call,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,_,_,_,_,rfl⟩ := Call.lazy call
    cases ok; exact .start call
  | resume =>
    rw [Initial.eval] at ok
    obtain ⟨a,success,ok⟩ := Defaults.splitBind ok
    obtain ⟨v,ran,log⟩ := normal_sound success
    cases ok; rw [log]; exact .resume ran

def Term.eval (h : Memory) : Term → Option (Answer V)
  | .input a => do return ⟨← a.eval h,h,[]⟩
  | .project x k => do return ⟨(← h.reply x).project k,h,[]⟩
  | .direct n k => do
    let d ← normal h n
    return ⟨d.value.project k,d.memory,d.events⟩
  | .resultType x => do
    let _ ← h.reply x
    return ⟨.primitive (.text (units "object")),h,[]⟩
  | .proto x => do
    let r ← h.reply x
    return ⟨.object (← r.object.prototype),h,[]⟩
  | .root => some ⟨.object 0,h,[]⟩

inductive Observed (h : Memory) : Term → Answer V → Prop where
  | input : Input.eval h a = some v → Observed h (.input a) ⟨v,h,[]⟩
  | project : h.reply x = some r →
      (Reply.object r).own (Projection.key k) = some (.fresh (r.project k)) →
      Observed h (.project x k) ⟨r.project k,h,[]⟩
  | direct : Invoked h n ⟨v,.normal r,t⟩ → r.object.own (Projection.key k) = some (.fresh (r.project k)) →
      Observed h (.direct n k) ⟨r.project k,t,[.next v (.normal r)]⟩
  | resultType : h.reply x = some r →
      Observed h (.resultType x) ⟨.primitive (.text (units "object")),h,[]⟩
  | proto : h.reply x = some r → r.object.prototype = some p →
      Observed h (.proto x) ⟨.object p,h,[]⟩
  | root : Observed h .root ⟨.object 0,h,[]⟩

theorem Term.eval_sound {h e r} (ok : Term.eval h e = some r) : Observed h e r := by
  cases e with
  | input =>
    rw [Term.eval] at ok
    obtain ⟨_,found,ok⟩ := Defaults.splitBind ok
    cases ok; exact .input found
  | project =>
    rw [Term.eval] at ok
    obtain ⟨reply,found,ok⟩ := Defaults.splitBind ok
    cases ok; exact .project found (reply.read _)
  | direct =>
    rw [Term.eval] at ok
    obtain ⟨a,ran,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,seen,log⟩ := normal_sound ran
    cases ok; rw [log]; exact .direct seen (a.value.read _)
  | resultType =>
    rw [Term.eval] at ok
    obtain ⟨_,found,ok⟩ := Defaults.splitBind ok
    cases ok; exact .resultType found
  | proto =>
    rw [Term.eval] at ok
    obtain ⟨_,found,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,root,ok⟩ := Defaults.splitBind ok
    cases ok; exact .proto found root
  | root => cases ok; exact .root
end JsProof.Test262.GeneratorMethod
