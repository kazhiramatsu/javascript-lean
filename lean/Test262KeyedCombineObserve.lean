import Test262KeyedCombineValues

/-!
A spread visits the Set in insertion order through the actual intrinsic
iterator. The resulting dense array and expected expression are evaluated
in source order. The pinned assert.js helper compares their lengths and
every entry by SameValue, including NaN and the distinction between zeros.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

def keysOf (xs : Keyed.Table) := (Keyed.elements xs).map Keyed.Entry.key

def spread (s : State) (i : ObjectId) : Option (List V) := do
  KeyedTable.verifyRead s.heap i (.symbol Symbols.Constant.iterator.id)
    (.object (KeyedIterator.method .set .values))
  let some ⟨.set,xs⟩ := s.table i | none
  KeyedTable.verifyRead s.heap (KeyedIterator.iterProto .set) (key "next")
    (.object (KeyedIterator.nextId .set))
  return keysOf xs

def Spread (s : State) (i : ObjectId) (vs : List V) :=
  ClassBoxed.Data s.heap i (.symbol Symbols.Constant.iterator.id)
    (.object (KeyedIterator.method .set .values)) ∧
  ∃ xs entries, s.table i = some ⟨.set,xs⟩ ∧
    ClassBoxed.Data s.heap (KeyedIterator.iterProto .set) (key "next")
      (.object (KeyedIterator.nextId .set)) ∧
    Keyed.Visits xs (.openAt 0) entries ∧ vs = entries.map Keyed.Entry.key

def reads (s : State) (i : ObjectId) (vs : List V) : Option Unit := do
  guard (decide (vs.length < 2^32))
  KeyedTable.verifyRead s.heap i Assign.lengthKey (.primitive (.number (.ofNat vs.length)))
  let actual ← KeyedTable.stream s.heap i 0 vs.length
  guard (decide (actual = vs))

def Reads (s : State) (i : ObjectId) (vs : List V) :=
  vs.length < 2^32 ∧
    ClassBoxed.Data s.heap i Assign.lengthKey (.primitive (.number (.ofNat vs.length))) ∧
    KeyedTable.Reads s.heap i 0 vs.length vs

def compare (s : State) (set expected : Expr) : Option State := do
  let (.object i,t) ← eval s set | none
  let vs ← spread t i
  let (.object a,u) ← KeyedTable.dense t vs | none
  let (.object b,z) ← eval u expected | none
  reads z a vs
  reads z b vs
  return z

def Compared (s : State) (set expected : Expr) (z : State) :=
  ∃ i t vs a u b, Evaluated s (.object i) t set ∧ Spread t i vs ∧
    KeyedTable.dense t vs = some (.object a,u) ∧ Evaluated u (.object b) z expected ∧
    Reads z a vs ∧ Reads z b vs

variable {s z : State} {i : ObjectId} {vs : List V} {set expected : Expr}

theorem spread_iff : spread s i = some vs ↔ Spread s i vs := by
  constructor
  · intro ok
    obtain ⟨_,iter,ok⟩ := unpack ok
    cases table : s.table i with
    | none => rw [table] at ok;cases ok
    | some t =>
      obtain ⟨b,xs⟩ := t
      rw [table] at ok
      cases b <;> try contradiction
      obtain ⟨_,next,done⟩ := unpack ok
      cases done
      exact ⟨KeyedTable.verify_iff.mp iter,_,_,table,KeyedTable.verify_iff.mp next,
        Keyed.visits_all _,rfl⟩
  · rintro ⟨iter,_,_,table,next,visits,rfl⟩
    refine repack (KeyedTable.verify_iff.mpr iter) ?_
    cases Keyed.visits_iff.mp visits
    rw [table]
    exact repack (KeyedTable.verify_iff.mpr next) rfl

theorem reads_iff : reads s i vs = some () ↔ Reads s i vs := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨_,length,ok⟩ := unpack ok
    obtain ⟨_,each,eq⟩ := unpack ok
    cases of_decide_eq_true (guarded eq)
    exact ⟨of_decide_eq_true (guarded bound),KeyedTable.verify_iff.mp length,
      KeyedTable.stream_iff.mp each⟩
  · rintro ⟨bound,length,each⟩
    exact repack (x := ()) (by rw [decide_eq_true bound];rfl)
      (repack (KeyedTable.verify_iff.mpr length)
        (repack (KeyedTable.stream_iff.mpr each) (by rw [decide_eq_true rfl];rfl)))

theorem compare_sound (ok : compare s set expected = some z) : Compared s set expected z := by
  obtain ⟨⟨receiver,_⟩,first,ok⟩ := unpack ok
  cases receiver <;> try contradiction
  obtain ⟨_,spread,ok⟩ := unpack ok
  obtain ⟨⟨a,_⟩,actual,ok⟩ := unpack ok
  cases a <;> try contradiction
  obtain ⟨⟨b,_⟩,target,ok⟩ := unpack ok
  cases b <;> try contradiction
  obtain ⟨_,left,ok⟩ := unpack ok
  obtain ⟨_,right,done⟩ := unpack ok
  cases done
  exact ⟨_,_,_,_,_,_,eval_sound first,spread_iff.mp spread,actual,eval_sound target,
    reads_iff.mp left,reads_iff.mp right⟩
end JsProof.Test262.KeyedCombine
