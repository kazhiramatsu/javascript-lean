import Test262MathNaNMatrix

/-!
Universal nested traversals. A row consumes either one array element or an ordered pair. The Cartesian product repeats all inner indices for every outer element, including repeated values. The Read and Success premises retain the indexed reads and complete conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects
open MathGather (values)


inductive Operation where
  | angle | extreme (greatest : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Operation.name : Operation → String
  | .angle => "atan2"
  | .extreme g => (MathGather.Family.extreme g).name

def Success : Operation → Vector → Prop
  | .angle,ns => ns.length = 2 ∧ MathExact.Computes ns .atan2 .nan ∧
    ∀ (S : Type) (ops : Strings.Ops S) (h : Heap S), MathGather.Prefix ops h (values ns) ns h
  | .extreme g,ns => ∀ (S : Type) (ops : Strings.Ops S) (h : Heap S),
    MathGather.Called ops (.extreme g) h (values ns) (.normal .nan,h)

def Applies (op : Operation) (p : Phase) := op = .angle → p.pair = true

theorem pair_ok (op : Operation) (p : Phase) (legal : Applies op p) (r : Row) :
    Success op (p.row r) := by
  cases op with
  | extreme g => exact fun _ ops h => MathGather.numeric_nan ops h _ (row_has p r) g
  | angle =>
    have pair := legal rfl
    cases p with
    | ab => exact ⟨rfl,.atan2 (.undefined rfl),fun _ ops h => MathGather.numbers ops h _⟩
    | ba =>
      refine ⟨rfl,.atan2 (.undefined ?_),fun _ ops h => MathGather.numbers ops h _⟩
      change (r.1.isNaN || true) = true
      exact Bool.or_true _
    | _ => cases pair

def pairs (xs : Vector) : List Row := xs.map (fun x => (x,x))

def product (xs ys : Vector) : List Row :=
  match xs with
  | [] => []
  | x::tail => ys.map (fun y => (x,y)) ++ product tail ys

theorem count (xs ys : Vector) : (product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => rw [product,List.length_nil,List.length_nil,Nat.zero_mul]
  | cons x tail ih =>
    rw [product,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def lastRow (start : Row) : List Row → Row
  | [] => start
  | r::rs => lastRow r rs

inductive Rows (op : Operation) (p : Phase) :
    Vector → List Row → List Vector → Vector → Prop
  | done : Rows op p a [] [] a
  | step (writes : Updated p a r b) (read : Reads b) (success : Success op b)
      (rest : Rows op p b rs args z) : Rows op p a (r::rs) (b::args) z

theorem Rows.length (q : Rows op p start rs args z) : args.length = rs.length := by
  induction q with
  | done => rfl
  | step _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Rows.results (q : Rows op p start rs args z) (member : x ∈ args) :
    Reads x ∧ Success op x := by
  induction q with
  | done => cases member
  | step _ read success _ ih =>
    cases member with
    | head => exact ⟨read,success⟩
    | tail _ mem => exact ih mem

theorem rows (legal : Applies op p) (ok : Ready p a) (r : Row) (rs : List Row) :
    Rows op p a (r::rs) ((r::rs).map p.row) (p.row (lastRow r rs)) := by
  induction rs generalizing a r with
  | nil => exact .step (step ok r) (row_read p r) (pair_ok op p legal r) .done
  | cons next rest ih =>
    exact .step (step ok r) (row_read p r) (pair_ok op p legal r) (ih .full next)

def pairLog (xs : Vector) := (pairs xs).map Phase.ab.row ++ (pairs xs).map Phase.ba.row
def tripleLog (xs : Vector) :=
  (product xs xs).map Phase.abc.row ++ (product xs xs).map Phase.bac.row ++
    (product xs xs).map Phase.bca.row

def log (op : Operation) (xs : Vector) :=
  match op with
  | .angle => pairLog xs
  | .extreme _ => [[Number.nan]] ++ pairLog xs ++ tripleLog xs

theorem pair_count (xs : Vector) : (pairLog xs).length = xs.length + xs.length := by
  rw [pairLog,pairs,List.length_append,List.length_map,List.length_map,List.length_map,List.length_map]

theorem triple_count (xs : Vector) :
    (tripleLog xs).length = xs.length*xs.length + xs.length*xs.length + xs.length*xs.length := by
  rw [tripleLog,List.length_append,List.length_append,List.length_map,List.length_map,
    List.length_map,count]

theorem log_count (xs : Vector) (op : Operation) :
    (log op xs).length = if op = .angle then 2*xs.length
      else 1 + 2*xs.length + 3*(xs.length*xs.length) := by
  cases op with
  | angle => rw [log,ite_eq_left rfl,pair_count,Nat.two_mul]
  | extreme g =>
    rw [log,ite_eq_right (by intro h; cases h),List.length_append,List.length_append,
      pair_count,triple_count,Nat.two_mul,show 3 = Nat.succ 2 from rfl,Nat.succ_mul,Nat.two_mul]
    rfl

end JsProof.Test262.MathNaN
