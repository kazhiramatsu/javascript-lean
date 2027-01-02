import FlowKeyedCombineValues

/-!
The iterator checks its own next method, skips tombstones and
reaches the closed cursor. Its length bound counts live entries
and one final done result. Each compared array is reread after
evaluation of the expected expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


def entries (table : Keyed.Table) : Nat → Code Keyed.Cursor (List Keyed.Entry)
  | 0 => .blocked "spread budget exhausted"
  | f+1 => .read fun cur =>
    match Keyed.advance table cur with
    | .done => .write .closed (.done [])
    | .yield e j => .write (.openAt j) ((entries table f).bind fun rest => .done (e::rest))

theorem entries_eq {table : Keyed.Table} {cur : Keyed.Cursor} {list : List Keyed.Entry}
    (visits : Keyed.Visits table cur list) (room : list.length < fuel) :
    effect (entries table fuel) cur = some (list,.closed) := by
  induction visits generalizing fuel with
  | stop exhausted =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ room)
    | succ => rw [entries,effect,Keyed.advance_iff.mpr exhausted];rfl
  | more hit _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ room)
    | succ =>
      rw [entries,effect,Keyed.advance_iff.mpr hit]
      dsimp only
      rw [effect,Flow.Linear.sequence,ih (Nat.lt_of_succ_lt_succ room)];rfl

theorem all_entries (table : Keyed.Table) :
    Trace (entries table (Keyed.size table+1)) (.openAt 0) (Keyed.elements table) .closed := by
  apply trace_iff.mpr
  apply entries_eq (Keyed.visits_all table)
  rw [Keyed.visits_count (Keyed.visits_all table)]
  exact Nat.lt_succ_self _

def spreadSet (s : KeyedCombine.State) (i : ObjectId) : Query.Op (List V) :=
  (KeyedTableComposition.expect s.heap i (.symbol Symbols.Constant.iterator.id)
    (.object (KeyedIterator.method .set .values))).bind fun _ =>
  match s.table i with
  | some ⟨.set,xs⟩ =>
    (KeyedTableComposition.expect s.heap (KeyedIterator.iterProto .set) (key "next")
      (.object (KeyedIterator.nextId .set))).bind fun _ =>
    (isolate (.openAt 0) (entries xs (Keyed.size xs+1))).bind fun result =>
      .done (result.1.map Keyed.Entry.key)
  | _ => .blocked "spread needs a Set"

theorem spread_eq (s : KeyedCombine.State) (i : ObjectId) :
    Query.eval (spreadSet s i) = spread s i := by
  rw [spreadSet,Query.bind,KeyedTableComposition.expect_eq,spread]
  apply continue_eq
  intro _
  cases s.table i with
  | none => rfl
  | some table =>
    obtain ⟨kind,xs⟩ := table
    cases kind with
    | set =>
      dsimp only
      rw [Query.bind,KeyedTableComposition.expect_eq]
      apply continue_eq
      intro _
      rw [Query.bind,Query.run,trace_iff.mp (all_entries xs)];rfl
    | _ => rfl

def arrayReads (s : KeyedCombine.State) (i : ObjectId) (vs : List V) : Query.Op Unit :=
  insist (decide (vs.length < 2^32)) <|
  (KeyedTableComposition.expect s.heap i Assign.lengthKey
    (.primitive (.number (.ofNat vs.length)))).bind fun _ =>
  (KeyedTableComposition.readAll s.heap i 0 vs.length).bind fun actual =>
    insist (decide (actual = vs)) (.done ())

theorem array_eq (s : KeyedCombine.State) (i : ObjectId) (vs : List V) :
    Query.eval (arrayReads s i vs) = reads s i vs := by
  rw [arrayReads,Query.test,reads]
  apply continue_eq;intro _
  rw [Query.bind,KeyedTableComposition.expect_eq]
  apply continue_eq;intro _
  rw [Query.bind,KeyedTableComposition.readAll_eq]
  apply continue_eq;intro actual
  rw [Query.test];cases decide (actual = vs) <;> rfl

end JsProof.Test262.KeyedCombineComposition
