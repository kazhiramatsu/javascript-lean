import Test262ArrayJoinNumbersRead
import ObjectArrayJoinDense

/-!
Run join on fresh ordinary array literals. Conversion of a primitive
Number is the only implementation parameter. The expected expression
and the delimiter conversion are evaluated separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArrayJoin (item Aligned)
abbrev Format := Number → Text

def raw (x : Number) : V := .primitive (.number x)

def string (format : Format) (h : Heap Unit) : V → Option (Outcome Unit Text)
  | .primitive (.text s) => some (.normal s,h)
  | .primitive (.number n) => some (.normal (format n),h)
  | _ => none

def start : Heap Unit := ⟨[],()⟩

def ops (format : Format) (xs : List Number) : ArrayJoin.Ops Unit :=
  ⟨ArrayJoin.Dense.base (ArrayJoin.Dense.array raw xs) 0,string format⟩

def argument : Option Text → V
  | none => .primitive .undef
  | some s => .primitive (.text s)

def Query.delimiter (q : Query) := q.separator.getD [44]

def Query.input (q : Query) (x : α) : List α :=
  if q.pair then [x,x] else [x]

def Query.expected (q : Query) (s : Text) :=
  if q.pair then s ++ q.infixText ++ s else s

def Query.check (q : Query) :=
  decide (q.delimiter.length ≤ 128) && decide (q.label.length ≤ 128) &&
    decide (q.pair = true → q.delimiter = q.infixText)

variable {q : Query} {s : Text} {r : Row} {format : Format}

theorem ready (q : Query) (n : Number) (format : Format) :
    ArrayJoin.delimiter (ops format (q.input n)) start (argument q.separator) =
      some (.normal q.delimiter,start) := by
  unfold Query.delimiter
  cases q.separator <;> rfl

theorem small (q : Query) (x : α) : (q.input x).length ≤ 10 := by
  unfold Query.input
  split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem count (q : Query) (n : Number) (s : Text) :
    (q.input n).length = (q.input s).length := by
  unfold Query.input
  split <;> rfl

theorem sampled {i y} {x : α} {z : β} (hit : item (q.input x) i = some y) :
    item (q.input z) i = some z ∧ y = x := by
  unfold Query.input at *
  cases b : q.pair <;> rw [b] at hit <;> cases i with
  | zero => cases hit;exact ⟨rfl,rfl⟩
  | succ j => cases j <;> cases hit <;> exact ⟨rfl,rfl⟩

theorem rendering (same : q.pair = true → q.delimiter = q.infixText) :
    ArrayJoin.render q.delimiter 0 [] (q.input s) = q.expected s := by
  unfold Query.input Query.expected
  cases b : q.pair
  · rfl
  · rw [same b]
    change (s ++ q.infixText) ++ s = _
    rw [List.append_assoc];rfl

def Joined (format : Format) (r : Row) (q : Query) :=
  ArrayJoin.Executes (ops format (q.input r.value)) start (.object 0) (argument q.separator)
    (.normal (q.expected r.expected),start) (q.input r.value).length

theorem join (width : r.expected.length ≤ 128) (layout : format r.value = r.expected)
    (yes : q.check = true) : Joined format r q ∧ (q.label ++ r.expected).length ≤ 256 := by
  rw [Query.check,Bool.and_eq_true,Bool.and_eq_true] at yes
  have size : (q.input r.value).length ≤ Arrays.maxLength := Nat.le_trans (small ..) (by decide)
  have good : Aligned (ops format (q.input r.value)) start 0 0 (q.input r.expected) := by
    intro j y atJ
    obtain ⟨hit,eq⟩ := sampled (z:=r.value) atJ
    rw [Nat.zero_add,eq]
    exact ⟨ArrayJoin.read_normal.mpr ⟨_,_,ArrayJoin.Dense.indexed raw size hit 0 start,
      by rw [← layout];rfl⟩,width⟩
  have sep : q.delimiter.length ≤ 128 := of_decide_eq_true yes.1.1
  have visit := good.begin sep (small ..)
  rw [← count q r.value,rendering (of_decide_eq_true yes.2)] at visit
  refine ⟨.ready (p:=⟨0,(q.input r.value).length,q.delimiter⟩)
    (ArrayJoin.Dense.prepared raw size 0 (string format) (ready ..)) visit,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add (show q.label.length ≤ 128 from of_decide_eq_true yes.1.2) width

/-- The single-element assertion pins the host's choice for this
value. This direction does not assume a bound on the host spelling. -/
theorem necessary (single : q.pair = false) (joined : Joined format r q) :
    format r.value = r.expected := by
  obtain ⟨p,h,units,prepared,picked,size,_,done⟩ := ArrayJoin.normal_result joined
  have small : (q.input r.value).length ≤ Arrays.maxLength :=
    Nat.le_trans (small ..) (by decide)
  have atStart := ArrayJoin.Dense.prepared raw small 0 (string format) (ready q r.value format)
  rw [ops,atStart] at prepared
  cases prepared
  change units.length = (q.input r.value).length at size
  rw [Query.input,single] at size
  rw [Query.expected,single] at done
  cases units with
  | nil => cases size
  | cons x xs =>
    cases xs with
    | cons => cases size
    | nil =>
      cases picked with
      | more getter convert _ =>
        rw [Query.input,single] at getter
        change some (Completion.normal (raw r.value),start) = _ at getter
        cases getter
        change some (Completion.normal (format r.value),start) = _ at convert
        cases convert
        exact done.symm

end JsProof.Test262.ArrayJoinNumbers
