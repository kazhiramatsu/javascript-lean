import ObjectTypedCallback

/-!
Typed scans consume each mandatory Get directly. The complete ordinary
trace is unchanged, including the iteration index, calls and exceptions.
This avoids re-parsing the decimal property name on every position.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Callback
open Values

open ArrayCallback (Loop Progress Tick Trail nextStep)

variable {S : Type}

def Plan.directTick (q : Plan S) (h : Heap S) (s : Progress) (p : Nat) : Option (Tick S) :=
  let i := q.index p
  (q.hooks.get h i).bind fun x =>
    (q.loop.present h s i x).map fun out => ⟨q.event s i x,out.1,out.2⟩

def Plan.rapid (q : Plan S) (h : Heap S) (s : Progress) (pos : Nat) : Nat → Option (Trail S)
  | 0 => if pos < q.length then none else some ⟨q.loop.finish s,h,[]⟩
  | fuel+1 =>
    if pos < q.length then
      (q.directTick h s pos).bind fun tick =>
        match nextStep tick.result with
        | .finish result => some ⟨result,tick.heap,[tick.event]⟩
        | .advance u => (q.rapid tick.heap u (pos+1) fuel).map (Trail.prepend tick.event)
    else some ⟨q.loop.finish s,h,[]⟩

variable {q : Plan S} {h : Heap S} {s : Progress} {p : Nat}

theorem tick_eq (bound : q.length ≤ Arrays.maxLength) (atPos : p < q.length) :
    q.loop.tick h s p = q.directTick h s p := by
  rw [Loop.tick,Plan.directTick]
  have probe := direct (q:=q) (h:=h) (Nat.lt_of_lt_of_le (in_bounds atPos) bound)
  dsimp only [Plan.index] at probe ⊢
  rw [probe]
  cases q.hooks.get h (q.loop.window.index p) <;> rfl

theorem rapid_eq (bound : q.length ≤ Arrays.maxLength) (fuel : Nat) :
    q.rapid h s p fuel = q.loop.scan h s p fuel := by
  induction fuel generalizing h s p with
  | zero => rfl
  | succ n ih =>
    rw [Plan.rapid,Loop.scan]
    change (if p < q.length then _ else _) = (if p < q.length then _ else _)
    split
    · rename_i active
      rw [tick_eq bound active]
      cases q.directTick h s p with
      | none => rfl
      | some tick =>
        dsimp only [Option.bind]
        cases nextStep tick.result with
        | finish _ => rfl
        | advance t => dsimp only;rw [ih]
    · rfl

def Plan.quick (q : Plan S) (h : Heap S) := q.rapid h q.loop.begin 0 q.length

theorem quick_eq (bound : q.length ≤ Arrays.maxLength) :
    q.quick h = q.run h := rapid_eq bound _

end JsProof.Objects.TypedArrays.Callback
