import Test262RegExpGlyphExec

/-! Two independently allocated arrays of string literals. Every
read below is justified by a fresh own dense slot, including after
the constructor and a subsequent successful exec allocate new nodes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpColumns
open Objects
open Values (Text)
open RegExpGlyph (Frame)
open StringScripts (World getter)
open StringFlags (Realm)

def field (s : Text) := some (Objects.Value.primitive (.text s))
def cells (xs : List Text) := xs.map field
def buffer (xs : List Text) := Arrays.build (some 1) xs.length (cells xs)

theorem literal (small : xs.length ≤ Arrays.maxLength) :
    Arrays.literal (some 1) (cells xs) = some (buffer xs) := by
  rw [Arrays.literal,cells,List.length_map,ite_eq_left small]
  rfl

theorem cell {xs : List Text} (tail : xs.drop i = s :: rest) :
    Arrays.slot (cells xs) i = field s ∧ xs.drop (i+1) = rest := by
  induction i generalizing xs with
  | zero => change xs = _ at tail;subst xs;exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases xs with
    | nil => cases tail
    | cons x xs => exact ih (xs := xs) tail

def Length (h : World) (j n : Nat) :=
  Get getter h j Assign.lengthKey (.object j) 3 (.normal (.primitive (.number (.ofNat n))),h)

def Entry (h : World) (j i : Nat) (s : Text) :=
  Get getter h j (Assign.indexKey i) (.object j) 3 (.normal (.primitive (.text s)),h)

theorem measured {h : World} (known : h.node j = some (buffer xs)) :
    Length h j xs.length :=
  ⟨_,.own known (d := Arrays.lengthDesc xs.length true) rfl,.data⟩

theorem retrieved {h : World} (known : h.node j = some (buffer xs))
    (small : xs.length ≤ Arrays.maxLength) (idx : i < Arrays.maxLength)
    (tail : xs.drop i = s :: rest) : Entry h j i s := by
  have hit := Arrays.literal_slot (literal small) i idx
  rw [(cell tail).1] at hit
  exact ⟨_,.own known hit,.data⟩

structure Table where
  patterns : List Text
  subjects : List Text
  deriving Repr, Lean.ToExpr

structure Pair where
  patterns : ObjectId
  subjects : ObjectId

def Fits (t : Table) :=
  t.patterns.length ≤ 65536 ∧ t.subjects.length = t.patterns.length

instance (t : Table) : Decidable (Fits t) := inferInstanceAs (Decidable (_ ∧ _))

def first (r : Realm) (t : Table) := r.heap.allocate (buffer t.patterns)
def second (r : Realm) (t : Table) := (first r t).2.allocate (buffer t.subjects)
def pair (r : Realm) (t : Table) : Pair := ⟨(first r t).1,(second r t).1⟩
def ready (r : Realm) (t : Table) := {r with heap := (second r t).2}

structure Stored (h : World) (p : Pair) (t : Table) : Prop where
  frame : Frame h
  left : h.node p.patterns = some (buffer t.patterns)
  right : h.node p.subjects = some (buffer t.subjects)

structure Made (r : Realm) (t : Table) : Prop where
  left : Arrays.literal (some 1) (cells t.patterns) = some (buffer t.patterns)
  right : Arrays.literal (some 1) (cells t.subjects) = some (buffer t.subjects)
  freshFirst : r.heap.node (pair r t).patterns = none
  freshSecond : (first r t).2.node (pair r t).subjects = none
  distinct : (pair r t).patterns ≠ (pair r t).subjects
  stored : Stored (ready r t).heap (pair r t) t

theorem Stored.grow (old : Stored h p t) (o : Object) : Stored (h.allocate o).2 p t :=
  ⟨old.frame.grow o,Heap.allocate_preserves old.left o,Heap.allocate_preserves old.right o⟩

theorem made {r : Realm} (known : Frame r.heap) (small : Fits t) : Made r t := by
  have cap : t.patterns.length ≤ Arrays.maxLength := Nat.le_trans small.1 (by decide)
  have one := r.heap.node_allocate (buffer t.patterns)
  have two := (first r t).2.allocate_fresh (buffer t.subjects)
  refine ⟨literal cap,literal (small.2 ▸ cap),r.heap.allocate_fresh (buffer t.patterns),two,?_,
    ⟨(known.grow (buffer t.patterns)).grow (buffer t.subjects),
      Heap.allocate_preserves one (buffer t.subjects),(first r t).2.node_allocate (buffer t.subjects)⟩⟩
  intro eq
  have same : (first r t).1 = (second r t).1 := eq
  have absent : (first r t).2.node (first r t).1 = none := by rw [same];exact two
  cases absent.symm.trans one

end JsProof.Test262.RegExpColumns
