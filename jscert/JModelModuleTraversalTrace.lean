import JModelModuleLogic
import JModelModuleTraversal
import FlowSeries

/-!
A trace segment names both the executing file and the ordinal resume
point. Keep each intermediate store visible to callers joining traces.
Clients that assert a final log at entry time split off that observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TraversalTrace

attribute [local congr] ModuleLogic.witness
open Test262
open ModuleTraversal (Trace)
open Flow (Plan Runs System)

variable {S Q R : Type} {sys : System S Q R}
  {s t : S} {op : S → String → Nat → Option S} {x : String} {i : Nat} {xs ys : Trace}

def event (op : S → String → Nat → Option S) (k : String × Nat) : Plan S Q R Unit :=
  .action (fun s => (op s k.1 k.2).map fun u => ((),u)) "unsupported module trace effect"

theorem event_iff : Runs sys (event op (x,i)) s () t ↔ op s x i = some t := by
  rw [event,Runs.action_iff]
  cases op s x i <;> simp

def Played (sys : System S Q R) (op : S → String → Nat → Option S)
    (s : S) (xs : Trace) (t : S) : Prop := Runs sys (Flow.Series.compile (event op) xs) s () t

theorem empty : Played sys op s [] t ↔ s = t := Flow.Series.empty

theorem cons : Played sys op s ((x,i)::xs) t ↔
    ∃ u, op s x i = some u ∧ Played sys op u xs t := by
  simp only [Played,Flow.Series.cons,event_iff]

theorem append : Played sys op s (xs ++ ys) t ↔
    ∃ u, Played sys op s xs u ∧ Played sys op u ys t :=
  Flow.Series.append

def Before (sys : System S Q R) (op : S → String → Nat → Option S) (root : String)
    (s : S) (xs : Trace) (t : S) :=
  ∃ prefixTrace, xs = prefixTrace ++ [(root,0)] ∧ Played sys op s prefixTrace t

theorem before_one {root} :
    Before sys op root s [(x,i)] t ↔ x = root ∧ i = 0 ∧ s = t := by
  constructor
  · rintro ⟨_ | ⟨pair,tail⟩,eq,run⟩
    · cases eq; exact ⟨rfl,rfl,empty.mp run⟩
    · cases tail <;> cases eq
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨[],rfl,empty.mpr rfl⟩

theorem before_cons {root k} :
    Before sys op root s ((x,i)::k::xs) t ↔
    ∃ u, op s x i = some u ∧ Before sys op root u (k::xs) t := by
  constructor
  · rintro ⟨_ | ⟨pair,tail⟩,eq,run⟩
    · cases eq
    · rw [List.cons_append] at eq
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      obtain ⟨u,first,more⟩ := cons.mp run
      exact ⟨u,first,tail,rest,more⟩
  · rintro ⟨u,first,tail,rest,more⟩
    exact ⟨(x,i)::tail,congrArg (List.cons _) rest,cons.mpr ⟨u,first,more⟩⟩

end JsProof.JSCert.Registered.TraversalTrace
