import FlowGeneratorMetaTerm

/-! The compiler preserves every result, including unsupported terms.
When an operand is absent the right operand cannot be evaluated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (plain flag key)

theorem has_eq (direct : Bool) (r : Seen) (s : World) (k : Key) :
    effect (has direct r k) s = (do
      let .object i := r.value | none
      if direct then guard ((← s.heap.node i).own (key "hasOwnProperty")).isNone
      plain (flag (← s.has i k)) s) := by
  rw [has]
  cases r.value with
  | object i =>
    dsimp only [effect]
    cases direct with
    | false => cases s.has i k <;> rfl
    | true =>
      rcases s.heap.node i with _|o
      · rfl
      dsimp only [fetch,Option.bind_eq_bind,Option.bind]
      cases (o.own (key "hasOwnProperty")).isNone <;> cases s.has i k <;> rfl
  | _ => rfl

theorem instance_eq (x y : Seen) (s : World) :
    effect (instanceTest x y) s = (do
      let .object i := y.value | none
      plain (flag (← s.instanceTest x.value i)) s) := by
  rw [instanceTest]
  cases y.value with
  | object i =>
    dsimp only [effect]
    cases s.instanceTest x.value i <;> rfl
  | _ => rfl

theorem eval_eq (hint : String) (e : Term) (s : World) :
    effect (eval hint e) s = e.eval s hint := by
  induction e generalizing s hint with
  | datum | functionCtor | symbol | ordinary | generator => rfl
  | binding x =>
    rw [eval,effect,Term.eval]
    cases s.read x <;> rfl
  | literal item =>
    rw [eval,wrap_eq,literal_eq,Term.eval]
  | construct name args =>
    rw [eval,construct_eq,Term.eval,Term.eval]
  | field e k ih =>
    rw [eval,Flow.Linear.sequence,ih,Term.eval]
    rcases e.eval s "" with _|⟨r,t⟩
    · rfl
    · exact field_eq r t k
  | call e args ih =>
    rw [eval,Flow.Linear.sequence,ih,Term.eval]
    rcases e.eval s "" with _|⟨r,t⟩
    · rfl
    · exact call_eq r t args
  | inspect op e ih =>
    rw [eval,Flow.Linear.sequence,ih,Term.eval]
    rcases e.eval s "" with _|⟨r,t⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [wrap_eq,Flow.Linear.action]
      cases t.inspect op r.value <;> rfl
  | has direct e k ih =>
    rw [eval,Flow.Linear.sequence,ih,Term.eval]
    rcases e.eval s "" with _|⟨r,t⟩
    · rfl
    · exact has_eq direct r t k
  | different a b left right =>
    rw [eval,Flow.Linear.sequence,left,Term.eval]
    rcases a.eval s "" with _|⟨x,t⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,right]
      cases b.eval t "" <;> rfl
  | instanceOf a b left right =>
    rw [eval,Flow.Linear.sequence,left,Term.eval]
    rcases a.eval s "" with _|⟨x,t⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,right]
      rcases b.eval t "" with _|⟨y,u⟩
      · rfl
      · exact instance_eq x y u

theorem eval_iff {hint : String} {e : Term} {s t : World} {r : Seen} :
    Runs machine (eval hint e) s r t ↔ e.eval s hint = some (r,t) := by
  rw [Flow.Linear.runs_iff,eval_eq]

theorem receiver {hint : String} {e : Term} {k : Key} {s t : World} {r : Seen}
    (ran : Runs machine (eval hint (.field e k)) s r t) :
    ∃ v i, Runs machine (eval "" e) s v t ∧ v.value = .object i ∧
      r.receiver = some i ∧ t.data i k = some r.value := by
  rw [eval,Runs.bind_iff] at ran
  obtain ⟨v,_,base,seen⟩ := ran
  rw [field] at seen
  cases found : v.value with
  | object i =>
    rw [found] at seen
    rw [Flow.Linear.runs_iff] at seen
    dsimp only [effect] at seen
    rcases key : World.data _ i k with _|value
    · rw [key] at seen; cases seen
    · rw [key] at seen; cases seen; exact ⟨v,i,base,found,rfl,key⟩
  | _ => rw [found] at seen; cases seen

end JsProof.Test262.GeneratorMetaComposition
