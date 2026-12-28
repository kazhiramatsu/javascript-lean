import Test262KeySequenceState

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeySequence
open Objects
open KeyIteration (V World text read owns)
open Values (Text Datum)

inductive Statement where
  | descriptor (x : String) (name : Text)
  | save (x : String) (e : Expression)
  | update (index : Nat) (value : Text)
  | remove (index : Nat)
  | equal (e : Expression) (expected : Datum)
  | truth (e : Expression)
  | search (x : String) (value : Text)
  | numbers (count start stride : Nat)
  deriving Repr, Lean.ToExpr

def truthy : V → Bool
  | .primitive v => v.truth
  | _ => true

def locate (s : Frame) (value : Text) (found : Bool) : List Text → Option Bool
  | [] => some found
  | name::rest => do
    let .primitive (.text v) ← read s.heap s.result (.string name) | none
    let keep := owns s.heap s.source (.string v) && decide (v = value)
    locate s value (found || keep) rest

def search (s : Frame) (x : String) (value : Text) : Option Frame := do
  let (ks,_) ← ForIn.run ForIn.still 160 s.heap (ForIn.start s.result)
  return s.save x (flag (← locate s value false ks))

theorem searched {s t x value} (ok : search s x value = some t) :
    ∃ ks b, ForIn.Walk ForIn.still s.heap (ForIn.start s.result) ks s.heap ∧
      locate s value false ks = some b ∧ t = s.save x (flag b) := by
  obtain ⟨⟨ks,h⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,seen,eq⟩ := Assign.bind_some_iff.mp more
  cases eq
  have walk := ForIn.sound ran
  have same : h = s.heap := walk.unchanged
  subst h
  exact ⟨ks,b,walk,seen,rfl⟩

def sequence (s : Frame) (stride : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,i,value =>
    decide (value + stride ≤ 9007199254740991) &&
      decide (read s.heap s.result (Assign.indexKey i) = some (text (NumberText.digits value))) &&
      sequence s stride n (i+1) (value+stride)

inductive Consecutive (s : Frame) (stride : Nat) : Nat → Nat → Nat → Prop where
  | done : Consecutive s stride 0 i value
  | next : value + stride ≤ 9007199254740991 →
      Objects.Get KeyIteration.invoke s.heap s.result (Assign.indexKey i) (.object s.result)
        s.heap.nodes.length (.normal (text (NumberText.digits value)),s.heap) →
      Consecutive s stride n (i+1) (value+stride) → Consecutive s stride (n+1) i value

theorem consecutive {s stride count i value} (ok : sequence s stride count i value = true) :
    Consecutive s stride count i value := by
  induction count generalizing i value with
  | zero => exact .done
  | succ _ ih =>
    obtain ⟨left,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨small,hit⟩ := Bool.and_eq_true_iff.mp left
    exact .next (of_decide_eq_true small) (KeyIteration.read_iff.mp (of_decide_eq_true hit))
      (ih tail)

def step (s : Frame) : Statement → Option Frame
  | .descriptor x name => capture s x name
  | .save x e => do return s.save x (← expression s e)
  | .update n v => overwrite s n v
  | .remove n => erase s n
  | .equal e expected => do
    guard (decide ((← expression s e) = .primitive expected))
    return s
  | .truth e => do
    guard (truthy (← expression s e))
    return s
  | .search x value => search s x value
  | .numbers count start stride => do
    guard (sequence s stride count 0 start)
    return s

def run (s : Frame) : List Statement → Option Frame
  | [] => some s
  | c :: rest => do run (← step s c) rest

inductive Steps : Frame → List Statement → Frame → Prop where
  | done : Steps s [] s
  | next : step s c = some t → Steps t rest u → Steps s (c::rest) u

theorem run_iff {s t : Frame} {cs : List Statement} : run s cs = some t ↔ Steps s cs t := by
  induction cs generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro p;cases p;rfl
  | cons c rest ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨t,left,right⟩
      exact .next left (ih.mp right)
    · intro p;cases p with
      | next first tail => exact ⟨_,first,ih.mpr tail⟩

end JsProof.Test262.KeySequence
