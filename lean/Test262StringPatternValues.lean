import Test262StringPatternFrame
import ObjectArraySearchProbe
import ObjectStringSearchLaws

/-! Expected entries are source literals and never obtained from
RegExpExec. Build the reference array once and read its current
properties independently after each match. No call can reach an array
through a user-defined getter in this closed fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternValues
open Objects
open Values (Text Datum Number)
open StringScripts (World getter)
open StringPattern (Pattern)

structure Table where
  id : ObjectId
  size : Nat

structure Frame where
  subject : Text
  table : Option Table := none
  prior : Option RegExpProtocol.Instance := none

def Frame.caller (f : Frame) : StringPattern.Frame :=
  ⟨.primitive (.text f.subject),f.prior⟩

def elements (xs : List Datum) := xs.map (fun x => some (Objects.Value.primitive x))

def literal (h : World) (xs : List Datum) : Option (Table × World) := do
  let obj ← Arrays.literal (some 1) (elements xs)
  let (i,t) := h.allocate obj
  return (⟨i,xs.length⟩,t)

structure Allocated (h : World) (xs : List Datum) (a : Table) (t : World) : Prop where
  fresh : h.node a.id = none
  node : ∃ o, t.node a.id = some o ∧ Arrays.literal (some 1) (elements xs) = some o ∧
    Arrays.lengthOf o = some (a.size,true) ∧ o.prototype = some 1
  count : a.size = xs.length

theorem allocated (ok : literal h xs = some (a,t)) : Allocated h xs a t := by
  obtain ⟨obj,made,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨size,proto⟩ := Arrays.literal_length made
  rw [elements,List.length_map] at size
  exact ⟨h.allocate_fresh obj,⟨obj,h.node_allocate obj,made,size,proto⟩,rfl⟩

def read (h : World) (i : ObjectId) (k : Key) : Option Objects.Value :=
  (StringMutation.read h i k).map Prod.fst

def Read (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) :=
  Get getter h i k (.object i) 3 (.normal v,h)

theorem read_ok (ok : read h i k = some v) : Read h i k v := by
  unfold read at ok
  cases got : StringMutation.read h i k with
  | none => rw [got] at ok;cases ok
  | some pair =>
    obtain ⟨x,t⟩ := pair
    rw [got] at ok
    cases ok
    have keep := RegExpExecReuse.preserved got
    subst t
    exact StringMutation.read_iff.mp got

inductive Field where
  | length | index | input
  | slot (n : Nat)
  | cursor
  deriving Lean.ToExpr

def Field.key (i : Nat) : Field → Key
  | .length => Assign.lengthKey
  | .index => RegExpUnit.indexKey
  | .input => RegExpUnit.inputKey
  | .slot n => Assign.indexKey n
  | .cursor => Assign.indexKey i

inductive Expected where
  | constant (d : Datum)
  | subject
  | array (field : Field)
  | last (q : Text)
  deriving Lean.ToExpr

def last (s q : Text) :=
  Strings.Occurrence.last s q (Strings.Search.lastStart s q .nan)

def Last (s q : Text) (i : Nat) :=
  i ≤ s.length - q.length ∧ Strings.Occurrence.At s q i ∧
    (∀ j, i < j → j ≤ s.length - q.length → ¬ Strings.Occurrence.At s q j) ∧
    Strings.Search.answer s q .nan .lastIndexOf = .number (.ofNat i)

theorem last_ok (ok : last s q = some i) : Last s q i := by
  obtain ⟨bound,atI,final⟩ := (Strings.Search.matches_last .nan).mp ok
  refine ⟨bound,atI,final,?_⟩
  change Strings.Search.index (last s q) = _
  rw [ok];rfl

def expected (f : Frame) (h : World) (i : Nat) : Expected → Option Objects.Value
  | .constant d => some (.primitive d)
  | .subject => some (.primitive (.text f.subject))
  | .array field => do read h (← f.table).id (field.key i)
  | .last q => do return .primitive (.number (.ofNat (← last f.subject q)))

inductive ExpectedValue (f : Frame) (h : World) (i : Nat) :
    Expected → Objects.Value → Prop where
  | fixed : ExpectedValue f h i (.constant d) (.primitive d)
  | subject : ExpectedValue f h i .subject (.primitive (.text f.subject))
  | array : f.table = some a → Read h a.id (field.key i) v →
      ExpectedValue f h i (.array field) v
  | last : Last f.subject q n → ExpectedValue f h i (.last q) (.primitive (.number (.ofNat n)))

theorem expected_ok (ok : expected f h i e = some v) : ExpectedValue f h i e v := by
  cases e with
  | constant => cases ok;exact .fixed
  | subject => cases ok;exact .subject
  | array =>
    obtain ⟨_,present,value⟩ := Assign.bind_some_iff.mp ok
    exact .array present (read_ok value)
  | last =>
    obtain ⟨_,pos,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .last (last_ok pos)

end JsProof.Test262.StringPatternValues
