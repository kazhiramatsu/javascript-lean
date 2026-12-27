import Test262StringCastObject

/-! A transient counter is represented by all of its recorded updates
since its last reset. Reassigning one counter to zero does not discard
the history of any other counter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
open Objects
open Values (Datum)

def Frame.write (x : Frame) (name : String) (value : Objects.Value) (counter := false) :=
  {x with heap.extra.locals := ⟨name,value,counter⟩ :: x.heap.extra.locals}

def clear (name : String) (ticks : List String) := ticks.filter (fun key => !(key == name))

def Frame.zero (x : Frame) (name : String) : Frame :=
  {x.write name (.primitive (.number .posZero)) true with
    heap.extra.ticks := clear name x.heap.extra.ticks}

theorem read_back (x : Frame) (name : String) (v : Objects.Value) :
    (x.write name v).heap.extra.read name = some v := by
  have yes : (name == name) = true := decide_eq_true rfl
  dsimp only [Frame.write,StringScripts.State.read,StringScripts.State.binding]
  rw [List.find?_cons]
  dsimp only
  rw [yes];rfl

theorem cleared (name : String) (ticks : List String) :
    (clear name ticks).filter (· == name) = [] := by
  induction ticks with
  | nil => rfl
  | cons x xs ih =>
    unfold clear at *
    rw [List.filter_cons]
    cases eq : x == name with
    | true => exact ih
    | false =>
      change (x :: _).filter _ = _
      rw [List.filter_cons,eq]
      exact ih

theorem reset (x : Frame) (name : String) :
    (x.zero name).heap.extra.count name = 0 := by
  change ((clear name x.heap.extra.ticks).filter (· == name)).length = 0
  rw [cleared];rfl

theorem others (x : Frame) (ne : other ≠ name) :
    (x.zero name).heap.extra.count other = x.heap.extra.count other := by
  change ((clear name x.heap.extra.ticks).filter (· == other)).length = _
  unfold StringScripts.State.count clear
  generalize x.heap.extra.ticks = ticks
  induction ticks with
  | nil => rfl
  | cons tag xs ih =>
    rw [List.filter_cons,List.filter_cons (x := tag) (xs := xs)]
    cases eq : tag == name with
    | true =>
      have same : tag = name := of_decide_eq_true eq
      have no : (tag == other) = false :=
        decide_eq_false (fun bad => ne (bad.symm.trans same))
      rw [no]; exact ih
    | false =>
      change ((tag :: _).filter _).length = _
      rw [List.filter_cons]
      split
      · exact congrArg Nat.succ ih
      · exact ih

inductive Atom where
  | datum (d : Datum)
  | name (id : String)
  deriving Repr, Lean.ToExpr

def Atom.read (x : Frame) : Atom → Option Objects.Value
  | .datum d => some (.primitive d)
  | .name key => x.heap.extra.read key

end JsProof.Test262.StringCast
