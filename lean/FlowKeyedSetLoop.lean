import FlowKeyedSetTick

/-!
A budget counts the terminal observation. The declarative Runs
judgment has no budget, so completeness quantifies over sufficient
budgets. The finite checker separately uses the exact fixed budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedSet
open Values Objects Flow.Linear
open Keyed (Table Size)
open Keyed.Combine (Hooks Answer Point choose seed scanTable asked breaks pulled finish)
open KeyedGate (Trace)
variable {S : Type} {s t : S} {p q : Point} {op : Keyed.Op} {o : Hooks S} {a : Answer}


variable {m : Actions S} {fuel : Nat}

def loop (m : Actions S) (op : Keyed.Op) : Nat → Point → Code S Answer
  | 0,_ => .blocked "set operation budget exhausted"
  | _+1,.done answer => .done answer
  | n+1,p => (tick m op p).bind (loop m op n)

theorem loop_eq (valid : Models m o) (op : Keyed.Op) (fuel : Nat) (p : Point) (s : S) :
    effect (loop m op fuel p) s = Keyed.Combine.run o op fuel s p := by
  induction fuel generalizing s p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | done => rfl
    | _ =>
      dsimp only [loop,Keyed.Combine.run]
      rw [Flow.Linear.sequence,tick_eq valid]
      apply continue_eq
      rintro ⟨q,t⟩;exact ih q t

theorem loop_iff (valid : Models m o) :
    Trace (loop m op fuel p) s a t ↔ Keyed.Combine.run o op fuel s p = some (a,t) := by
  rw [Trace,trace_iff,loop_eq valid]

def Enough (test : Nat → Prop) : Prop := ∃ threshold, ∀ n, threshold ≤ n → test n

variable {P Q : Nat → Prop}

theorem Enough.combine (l : Enough P) (r : Enough Q) : Enough fun n => P n ∧ Q n := by
  obtain ⟨i,left⟩ := l
  obtain ⟨j,right⟩ := r
  exact ⟨i+j,fun n le => ⟨left n (Nat.le_trans (Nat.le_add_right ..) le),
    right n (Nat.le_trans (Nat.le_add_left ..) le)⟩⟩

theorem Enough.map (l : Enough P) (f : ∀ n, P n → Q n) : Enough Q := by
  obtain ⟨i,left⟩ := l
  exact ⟨i,fun n le => f n (left n le)⟩

theorem Enough.once (l : Enough P) : ∃ n, P n := by
  obtain ⟨i,left⟩ := l
  exact ⟨i,left i (Nat.le_refl _)⟩

theorem Enough.pure {p : Prop} (h : p) : Enough (fun _ => p) := ⟨0,fun _ _ => h⟩

theorem complete (valid : Models m o) (ok : Keyed.Combine.Runs o op s p a t) :
    Enough fun n => Trace (loop m op n p) s a t := by
  obtain ⟨i,available⟩ := ok.complete
  exact ⟨i,fun n le => (loop_iff valid).mpr (available n le)⟩

theorem sound (valid : Models m o) (ok : Trace (loop m op fuel p) s a t) :
    Keyed.Combine.Runs o op s p a t :=
  Keyed.Combine.run_sound ((loop_iff valid).mp ok)

theorem runs_iff (valid : Models m o) :
    (∃ n, Trace (loop m op n p) s a t) ↔ Keyed.Combine.Runs o op s p a t :=
  ⟨fun ⟨_,ran⟩ => sound valid ran,fun ran => (complete valid ran).once⟩

theorem unique {a' : Answer} {t' : S} {n' : Nat} (valid : Models m o)
    (left : Trace (loop m op fuel p) s a t)
    (right : Trace (loop m op n' p) s a' t') : a = a' ∧ t = t' :=
  (sound valid left).unique (sound valid right)

end JsProof.Test262.KeyedSet
