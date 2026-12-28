import ObjectArrayRange
import ObjectOutcomeTrace

/-!
ECMA-262 (2025) §23.1.3.1. Observe the exact heap at each conversion.
The length snapshot remains live even when the offset changes the object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayRange.At
open Values

variable {S : Type}

def lookup (ops : ArraySearch.Ops S) (h : Heap S) (i n : Nat) (x : Offset) : Option (Outcome S Value) :=
  match index n x with
  | none => some (.normal .undef,h)
  | some k => ops.get h i (Assign.indexKey k)

def run (ops : ArraySearch.Ops S) (h : Heap S) (receiver argument : Value) :=
  Outcome.after (ArraySearch.toObject ops h receiver) fun i u =>
    Outcome.after (ops.get u i Assign.lengthKey) fun raw v =>
      Outcome.after (ops.convert v raw) fun len w =>
        Outcome.after (ops.convert w argument) fun x t =>
          lookup ops t i (ArraySearch.toLength len) x

inductive Read (ops : ArraySearch.Ops S) (h : Heap S) (i n : Nat) (x : Offset) :
    Outcome S Value → Prop where
  | outside : index n x = none → Read ops h i n x (.normal .undef,h)
  | inside : index n x = some k → k < n →
      ops.get h i (Assign.indexKey k) = some out → Read ops h i n x out

def Reached (ops : ArraySearch.Ops S) (h : Heap S) (receiver argument : Value) :=
  Outcome.Then (ArraySearch.toObject ops h receiver) fun i u =>
    Outcome.Then (ops.get u i Assign.lengthKey) fun raw v =>
      Outcome.Then (ops.convert v raw) fun len w =>
        Outcome.Then (ops.convert w argument) fun x t =>
          Read ops t i (ArraySearch.toLength len) x

variable {ops : ArraySearch.Ops S} {h t : Heap S} {i n : Nat} {x : Offset}
  {receiver argument : Value} {out : Outcome S Value}

theorem lookup_iff : lookup ops h i n x = some out ↔ Read ops h i n x out := by
  constructor
  · unfold lookup
    cases hit : index n x with
    | none => intro ok; cases ok; exact .outside hit
    | some k => exact fun ok => .inside hit (index_lt hit) ok
  · intro ok
    cases ok with
    | outside miss => rw [lookup,miss]
    | inside hit _ got => rw [lookup,hit];exact got

theorem run_iff : run ops h receiver argument = some out ↔ Reached ops h receiver argument out := by
  unfold run Reached
  exact Outcome.then_iff fun _ _ => Outcome.then_iff fun _ _ =>
    Outcome.then_iff fun _ _ => Outcome.then_iff fun _ _ => lookup_iff

theorem converted {raw : Value} {length : Offset} {u v w : Heap S}
    (boxed : ArraySearch.toObject ops h receiver = some (.normal i,u))
    (sized : ops.get u i Assign.lengthKey = some (.normal raw,v))
    (measured : ops.convert v raw = some (.normal length,w))
    (position : ops.convert w argument = some (.normal x,t)) :
    run ops h receiver argument = lookup ops t i (ArraySearch.toLength length) x := by
  rw [run,boxed]
  dsimp only [Outcome.after,Option.bind,Outcome.bind]
  rw [sized]
  dsimp only [Option.bind,Outcome.bind]
  rw [measured]
  dsimp only [Option.bind,Outcome.bind]
  rw [position]

theorem empty_converts {raw : Value} {length : Offset} {u v w : Heap S}
    (boxed : ArraySearch.toObject ops h receiver = some (.normal i,u))
    (sized : ops.get u i Assign.lengthKey = some (.normal raw,v))
    (measured : ops.convert v raw = some (.normal length,w))
    (empty : ArraySearch.toLength length = 0) (pos : ops.convert w argument = some (.normal x,t)) :
    run ops h receiver argument = some (.normal .undef,t) := by
  rw [converted boxed sized measured pos,empty]
  cases x <;> simp only [lookup,index,Nat.not_lt_zero,↓reduceIte]

private theorem after_after {A B C : Type} (first : Option (Outcome S A))
    (f : A → Heap S → Option (Outcome S B)) (g : B → Heap S → Option (Outcome S C)) :
    Outcome.after (Outcome.after first f) g =
      Outcome.after first (fun a u => Outcome.after (f a u) g) := by
  cases first with
  | none => rfl
  | some p => cases p with | mk result _ => cases result <;> rfl

private theorem after_eq {A B : Type} {first : Option (Outcome S A)}
    {f g : A → Heap S → Option (Outcome S B)} (same : ∀ a t, f a t = g a t) :
    Outcome.after first f = Outcome.after first g := by
  cases first with
  | none => rfl
  | some p =>
    cases p with
    | mk result t =>
      cases result with
      | normal a => exact same a t
      | _ => rfl

theorem invoke_eq (full : Ops S) (h : Heap S) (v : Value) (args : List Value) (budget : Nat) :
    invoke full h ⟨.atIndex,v,args⟩ budget = run full.edit.base h v (arg args 0) := by
  let finish := fun (p : Plan) (t : Heap S) =>
    if p.work ≤ budget then (perform full t p.script).map (Outcome.map fun _ => p.answer)
    else none
  change Outcome.after
    (Outcome.after (ArraySearch.toObject full.edit.base h v) fun i u =>
      Outcome.after
        (Outcome.after (full.edit.base.get u i Assign.lengthKey) (fun raw a => full.edit.base.convert a raw))
        fun len w => Outcome.after (full.edit.base.convert w (arg args 0)) fun x t =>
          atPosition full t i (ArraySearch.toLength len) x) finish = _
  rw [after_after]
  unfold run
  apply after_eq
  intro i u
  rw [after_after,after_after]
  apply after_eq
  intro raw a
  apply after_eq
  intro len b
  rw [after_after]
  apply after_eq
  intro x t
  unfold atPosition lookup
  cases index (ArraySearch.toLength len) x with
  | none => rfl
  | some k =>
    dsimp only
    cases full.edit.base.get t i (Assign.indexKey k) with
    | none => rfl
    | some p => cases p with | mk result _ => cases result <;> rfl

theorem executes {full : Ops S} {args : List Value} :
    Reached full.edit.base h receiver (arg args 0) out ↔
      Executes full h ⟨.atIndex,receiver,args⟩ out 0 := by
  rw [← run_iff, ← invoke_eq full h receiver args 0, invoke_iff]
  constructor
  · rintro ⟨n,done,small⟩
    have eq := Nat.eq_zero_of_le_zero small
    exact eq ▸ done
  · exact fun step => ⟨_,step,Nat.le_refl _⟩

end JsProof.Objects.ArrayRange.At
