import JModelJSONSeries
import JModelJSONSetupPlan

/-!
Evaluate value, replacer and spacing expressions left to right.
Derive the operation table from the last argument's resulting heap.
Statements expose both boundary heaps and permit prefix decomposition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONCommands
open Objects
open Values (Text)
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {S X : Type}

def operand (eval : Heap S → X → Option (Objects.Value × Heap S)) (x : X) :
    Code (Heap S) Objects.Value := .action (fun h => eval h x) "invalid argument"

def call (eval : Heap S → X → Option (Objects.Value × Heap S))
    (ops : Heap S → JSONSetup.Ops S) (n proto : Nat) (x y z : X) :
    JSONEffect.Op S (Option Text) :=
  (operand eval x).bind fun v =>
    (operand eval y).bind fun r =>
      (operand eval z).bind fun space =>
        .read fun h => JSONSetupPlan.run (ops h) n proto v r space

theorem apply_call {eval ops n proto} {x y z : X} {s : Heap S} {out} :
    JSONEffect.Emit (call eval ops n proto x y z) s out ↔
    ∃ v t r u gap h, eval s x = some (v,t) ∧ eval t y = some (r,u) ∧
      eval u z = some (gap,h) ∧ JSONSetup.Run (ops h) n proto h v r gap out := by
  rw [JSONEffect.Emit,call,AsyncMachine.bind]
  constructor
  · rintro ⟨v,t,first,rest⟩
    obtain ⟨r,u,second,rest⟩ := AsyncMachine.bind.mp rest
    obtain ⟨gap,h,third,body⟩ := AsyncMachine.bind.mp rest
    rw [AsyncMachine.relation,Flow.Runs.read_iff] at body
    exact ⟨v,t,r,u,gap,h,ImmutableMachine.action.mp first,ImmutableMachine.action.mp second,
      ImmutableMachine.action.mp third,JSONSetupPlan.run_iff.mp (AsyncMachine.relation.mpr body)⟩
  · rintro ⟨v,t,r,u,gap,h,one,two,three,result⟩
    refine ⟨v,t,ImmutableMachine.action.mpr one,AsyncMachine.bind.mpr
      ⟨r,u,ImmutableMachine.action.mpr two,AsyncMachine.bind.mpr
        ⟨gap,h,ImmutableMachine.action.mpr three,?_⟩⟩⟩
    rw [AsyncMachine.relation,Flow.Runs.read_iff]
    exact AsyncMachine.relation.mp (JSONSetupPlan.run_iff.mpr result)

theorem same {eval ops n proto} {x y z : X} {s : Heap S} {left right}
    (l : JSONEffect.Emit (call eval ops n proto x y z) s left)
    (r : JSONEffect.Emit (call eval ops n proto x y z) s right) : left = right :=
  Option.some.inj ((JSONEffect.emitted.mp l).symm.trans (JSONEffect.emitted.mp r))

theorem steps {act next : X → S → S → Prop} {seq : S → List X → S → Prop}
    (action : ∀ {x i j}, act x i j ↔ next x i j)
    (empty : ∀ {i j}, seq i [] j ↔ i = j)
    (entry : ∀ {x i j tail}, seq i (x::tail) j ↔ ∃ t, next x i t ∧ seq t tail j)
    {s t p} : JSONSeries.Trace act s p t ↔ seq s p t := by
  induction p generalizing s with
  | nil =>
    rw [empty]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .done
  | cons x xs ih =>
    rw [JSONSeries.head,entry]
    exact exists_congr fun _ => and_congr action ih

end JsProof.JSCert.Registered.JSONCommands
