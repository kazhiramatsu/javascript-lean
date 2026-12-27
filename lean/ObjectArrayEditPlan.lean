import ObjectArrayCallback

/-! ECMA-262 (2025) §§23.1.3.28 and 23.1.3.31. Slice and splice
first select a half-open interval of the captured length. The source
tail moves in opposite directions for shrink and growth. A plan carries
a cheap work count so the checker can refuse an oversized traversal
before allocating any list of operations. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayEdit

inductive Method where
  | slice | splice
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  method : Method
  receiver : Value
  args : List Value
  deriving Repr, DecidableEq, Lean.ToExpr

def relative (length : Nat) (n : ArraySearch.Offset) : Nat :=
  min length (ArraySearch.forward length (some n))

def clamp (limit : Nat) : ArraySearch.Offset → Nat
  | .natural n => min limit n
  | .posInfinity => limit
  | _ => 0

def Request.start (r : Request) : Value := r.args.head?.getD .undef

-- Only slice treats an explicit undefined end like a missing end.
def Request.second (r : Request) : Option Value :=
  match r.method,r.args with
  | .slice,_ :: .primitive .undef :: _ => none
  | _,_ :: x :: _ => some x
  | _,_ => none

def Request.items (r : Request) : List Value :=
  match r.method with
  | .slice => []
  | .splice => r.args.drop 2

def Request.count (r : Request) (len k : Nat) (second : ArraySearch.Offset) : Nat :=
  match r.method,r.second with
  | .slice,none => len - k
  | .slice,some _ => relative len second - k
  | .splice,none => if r.args.isEmpty then 0 else len-k
  | .splice,some _ => clamp (len-k) second

structure Plan where
  method : Method
  source : ObjectId
  target : ObjectId
  size : Nat
  start : Nat
  count : Nat
  items : List Value
  deriving Repr, DecidableEq

def Request.plan (r : Request) (source target size : Nat) (first second : ArraySearch.Offset) : Plan :=
  let k := relative size first
  ⟨r.method,source,target,size,k,r.count size k second,r.items⟩

def Plan.finalLength (p : Plan) := p.size-p.count+p.items.length
def Plan.tail (p : Plan) := p.size-p.start-p.count

theorem relative_le (len : Nat) (n : ArraySearch.Offset) : relative len n ≤ len := Nat.min_le_left _ _

theorem negative (len n : Nat) : relative len (.negative n) = len - (n+1) :=
  Nat.min_eq_right (Nat.sub_le ..)

theorem extremes (len : Nat) : relative len .negInfinity = 0 ∧ relative len .posInfinity = len :=
  ⟨Nat.min_eq_right (Nat.zero_le _),Nat.min_eq_right (Nat.le_refl _)⟩

theorem clamp_le (len : Nat) (n : ArraySearch.Offset) : clamp len n ≤ len := by
  cases n with
  | natural => exact Nat.min_le_left _ _
  | posInfinity => exact Nat.le_refl _
  | _ => exact Nat.zero_le _

theorem count_le (r : Request) (len k : Nat) (n : ArraySearch.Offset) :
    r.count len k n ≤ len-k := by
  unfold Request.count
  cases r.method <;> cases r.second
  · exact Nat.le_refl _
  · exact Nat.sub_le_sub_right (relative_le len n) _
  · change (if r.args.isEmpty then 0 else len-k) ≤ _
    cases r.args.isEmpty with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _
  · exact clamp_le _ _

theorem within (r : Request) (i j len : Nat) (x y : ArraySearch.Offset) :
    let p := r.plan i j len x y
    p.start + p.count ≤ len := by
  let k := relative len x
  exact Nat.le_trans (Nat.add_le_add_left (count_le r len k y) k)
    (Nat.le_of_eq (Nat.add_sub_of_le (relative_le len x)))

theorem no_arguments (v : Value) (n k : Nat) (x : ArraySearch.Offset) :
    Request.count ⟨.splice,v,[]⟩ n k x = 0 ∧ Request.count ⟨.slice,v,[]⟩ n k x = n-k :=
  ⟨rfl,rfl⟩

theorem omitted (v start : Value) (n k : Nat) (x : ArraySearch.Offset) :
    Request.count ⟨.splice,v,[start]⟩ n k x = n-k ∧
    Request.count ⟨.splice,v,[start,.undef]⟩ n k (.natural 0) = 0 ∧
    Request.count ⟨.slice,v,[start,.undef]⟩ n k x = n-k :=
  ⟨rfl,Nat.min_eq_right (Nat.zero_le _),rfl⟩

inductive Action where
  | copy (source target fromIndex toIndex : Nat)
  | move (source fromIndex toIndex : Nat)
  | erase (source index : Nat)
  | put (source index : Nat) (value : Value)
  | resize (source size : Nat)
  deriving Repr, DecidableEq

def Plan.copies (p : Plan) : List Action :=
  (List.range p.count).map fun j => .copy p.source p.target (p.start+j) j

def Plan.movement (p : Plan) (j : Nat) : Action :=
  .move p.source (p.start+p.count+j) (p.start+p.items.length+j)

def Plan.moves (p : Plan) : List Action :=
  if p.items.length = p.count then [] else
  let indices := List.range p.tail
  (if p.items.length < p.count then indices else indices.reverse).map p.movement

def Plan.deletions (p : Plan) : List Action :=
  (List.range (p.count-p.items.length)).map fun j => .erase p.source (p.size-(j+1))

def placements (source k : Nat) : List Value → List Action
  | [] => []
  | x :: xs => .put source k x :: placements source (k+1) xs

def Plan.changes (p : Plan) : List Action :=
  match p.method with
  | .slice => []
  | .splice =>
    p.moves ++ p.deletions ++ placements p.source p.start p.items ++ [.resize p.source p.finalLength]

def Plan.script (p : Plan) := p.copies ++ .resize p.target p.count :: p.changes

def Plan.work (p : Plan) :=
  p.count + (match p.method with
    | .slice => 0
    | .splice => (if p.items.length = p.count then 0 else p.tail) +
        (p.count-p.items.length) + p.items.length + 1) + 1

theorem placements_length (i k : Nat) (xs : List Value) : (placements i k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons v vs ih => rw [placements,List.length_cons,ih]; rfl

theorem moves_length (p : Plan) : p.moves.length =
    if p.items.length = p.count then 0 else p.tail := by
  unfold Plan.moves
  split
  · rfl
  · dsimp only
    split <;> simp only [List.length_map,List.length_reverse,List.length_range]

theorem work_exact (p : Plan) : p.script.length = p.work := by
  simp only [Plan.script,Plan.copies,List.length_append,List.length_map,List.length_range,
    List.length_cons,Plan.work,Plan.changes]
  cases p.method with
  | slice => rfl
  | splice =>
    simp only [List.length_append,moves_length,Plan.deletions,List.length_map,
      List.length_range,placements_length,List.length_cons,List.length_nil]
    rfl

theorem shrink (p : Plan) (smaller : p.items.length < p.count) :
    p.moves = (List.range p.tail).map p.movement := by
  rw [Plan.moves,ite_eq_right (Nat.ne_of_lt smaller)]
  exact congrArg (List.map p.movement) (ite_eq_left smaller)

theorem grow (p : Plan) (larger : p.count < p.items.length) :
    p.moves = (List.range p.tail).reverse.map p.movement ∧ p.deletions = [] := by
  constructor
  · rw [Plan.moves,ite_eq_right (Nat.ne_of_gt larger)]
    exact congrArg (List.map p.movement) (ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt larger)))
  · rw [Plan.deletions,Nat.sub_eq_zero_of_le (Nat.le_of_lt larger)]
    rfl

theorem unchanged_width (p : Plan) (same : p.items.length = p.count) :
    p.moves = [] ∧ p.deletions = [] := by
  rw [Plan.moves,ite_eq_left same,Plan.deletions,same,Nat.sub_self]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.ArrayEdit
