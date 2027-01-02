import JModelUpdateFile
import ObjectUpdateOrder

/-!
Changing position is safe where the expression value is discarded.
For initializers and checks, the value matters. The two successful
reads expose the new and converted old values in the same final store.
Abrupt updates retain the same failure and its effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Postfix
open Test262 Test262.Update
open GeneratorMeta (V)
open ObjectBox (World State)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
open Objects.Update (Operation)

variable {Q R : Type} {sys : System World Q R}
  {h t : World} {v : V}

open Objects.Update (Direction Position)
variable {lhs : Target} {d : Direction} {pos other : Position}

theorem pair {x y : V} {u : World}
    (a : Runs sys (change ⟨d,.before⟩ lhs) h (.normal x) t)
    (b : Runs sys (change ⟨d,.after⟩ lhs) h (.normal y) u) :
    t = u ∧ Objects.Update.adjust (actions lhs).sum d y = some x :=
  Objects.Update.agrees (changed.mp a) (changed.mp b)

theorem fails {out : Objects.Completion V} (bad : ∀ r, out ≠ .normal r)
    (a : Runs sys (change ⟨d,pos⟩ lhs) h out t) (other : Position) :
    Runs sys (change ⟨d,other⟩ lhs) h out t :=
  changed.mpr (Objects.Update.abrupt_same bad (changed.mp a) other)

theorem ignored (a : Runs sys (command (.run ⟨d,pos⟩ lhs)) h () t) (other : Position) :
    Runs sys (command (.run ⟨d,other⟩ lhs)) h () t := by
  cases step.mp a with
  | run ok =>
    obtain ⟨_,_,_,both,_⟩ := Objects.Update.paired ok
    exact step.mpr (.run (both other))

theorem replace {front back : List Command} :
    Runs sys (Flow.Series.compile command (front ++ .run ⟨d,pos⟩ lhs :: back)) h () t ↔
    Runs sys (Flow.Series.compile command (front ++ .run ⟨d,other⟩ lhs :: back)) h () t := by
  rw [Flow.Series.append,Flow.Series.append]
  constructor
  · rintro ⟨u,a,b⟩
    obtain ⟨z,first,last⟩ := Flow.Series.cons.mp b
    exact ⟨u,a,Flow.Series.cons.mpr ⟨z,ignored first other,last⟩⟩
  · rintro ⟨u,a,b⟩
    obtain ⟨z,first,last⟩ := Flow.Series.cons.mp b
    exact ⟨u,a,Flow.Series.cons.mpr ⟨z,ignored first pos,last⟩⟩

def variant (front back : List Command) (lhs : Target) (d : Direction) (pos : Position) :
    Update.Program :=
  ⟨front ++ .run ⟨d,pos⟩ lhs :: back⟩

theorem setup {front back : List Command} :
    (front ++ .run ⟨d,pos⟩ lhs :: back).foldl Update.prepare h =
      (front ++ .run ⟨d,other⟩ lhs :: back).foldl Update.prepare h := by
  induction front generalizing h with
  | nil => rfl
  | cons c cs ih => exact ih (h := Update.prepare h c)

theorem equivalent {front back : List Command} :
    ReadProgram.Trace (program (variant front back lhs d pos)) Update.initial () t ↔
    ReadProgram.Trace (program (variant front back lhs d other)) Update.initial () t := by
  rw [path,path,← executed (sys := Flow.Linear.machine),← executed (sys := Flow.Linear.machine)]
  dsimp only [variant,Update.start]
  rw [setup (other := other) (pos := pos)]
  exact replace

theorem checked_equally {front back : List Command} :
    (variant front back lhs d pos).check = (variant front back lhs d other).check := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff]
  apply exists_congr
  intro t
  have eq := equivalent (front := front) (back := back) (lhs := lhs) (d := d)
    (pos := pos) (other := other) (t := t)
  rw [path,path] at eq
  unfold Passed
  apply and_congr _ (and_congr _ eq)
  all_goals
    dsimp only [variant]
    rw [List.any_append,List.any_append,List.any_cons,List.any_cons]
    exact Iff.rfl

end JsProof.JSCert.Registered.Postfix
