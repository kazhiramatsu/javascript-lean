import Test262KeyedIteratorCreate

/-!
The resume rule locates the actual iterator and looks up its owner's
table afresh. next() creates an ordinary result even when discarded.
The table is unchanged and the iterator cursor alone advances.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Cursor Scan Entry)
open KeyedTable (Brand Binding Leaf)
open ObjectBox (World)

abbrev Dest := Option (Binding × String)

def advance (s : State) (i : ObjectId) (it : Iterator) (xs : Keyed.Table)
    (dest : Dest) : Option State := do
  let scan := Keyed.advance xs it.cursor
  let (v,t) ← pack s.data it scan
  let u ← binding t v dest
  return State.store {s with data := u} i {it with cursor := scan.cursor}

def Advanced (s : State) (i : ObjectId) (it : Iterator) (xs : Keyed.Table)
    (dest : Dest) (z : State) :=
  ∃ scan v t u, Keyed.Advanced xs it.cursor scan ∧ Packed s.data it v t scan ∧
    binding t v dest = some u ∧ z = State.store {s with data := u} i {it with cursor := scan.cursor}

def next (s : State) (x : String) (dest : Dest) : Option State := do
  let i ← KeyedTable.bound s.data x
  let it ← s.find i
  KeyedTable.verifyRead s.data.heap i (key "next") (.object (nextId it.kind))
  let table ← s.data.table it.owner
  guard (decide (table.kind = it.kind))
  advance s i it table.entries dest

def Resumed (s : State) (x : String) (dest : Dest) (z : State) :=
  ∃ i it xs, ObjectBox.lookup s.data.heap x = some (.object i) ∧ s.find i = some it ∧
    ClassBoxed.Data s.data.heap i (key "next") (.object (nextId it.kind)) ∧
    s.data.table it.owner = some ⟨it.kind,xs⟩ ∧ Advanced s i it xs dest z

variable {s z : State} {a b : KeyedTable.State} {x : String} {d : Dest}
  {i : ObjectId} {it : Iterator} {xs : Keyed.Table} {v : V} {scan : Scan}

theorem advance_iff : advance s i it xs d = some z ↔ Advanced s i it xs d z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨_,write,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,Keyed.advance_iff.mp rfl,pack_iff.mp made,write,rfl⟩
  · rintro ⟨_,_,_,_,step,made,write,rfl⟩
    unfold advance
    rw [Keyed.advance_iff.mpr step]
    exact repack (pack_iff.mpr made) (repack write rfl)

theorem next_iff : next s x d = some z ↔ Resumed s x d z := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨⟨brand,_⟩,table,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    have eq : brand = _ := of_decide_eq_true (guarded same)
    cases eq.symm
    exact ⟨_,_,_,KeyedTable.bound_iff.mp bound,found,KeyedTable.verify_iff.mp read,
      table,advance_iff.mp ok⟩
  · rintro ⟨_,_,_,bound,found,read,table,ok⟩
    exact repack (KeyedTable.bound_iff.mpr bound) (repack found
      (repack (KeyedTable.verify_iff.mpr read) (repack table
        (repack (x := ()) (by dsimp only;rw [decide_eq_true rfl];rfl) (advance_iff.mpr ok)))))

theorem Packed.unchanged (ok : Packed a it v b scan) : b.tables = a.tables := by
  cases scan with
  | done => cases ok; rfl
  | yield e _ =>
    obtain ⟨_,_,payload,made⟩ := ok
    cases made
    unfold Payload at payload
    split at payload
    · cases payload.2; rfl
    · cases payload.2; rfl
    · obtain ⟨_,_,done⟩ := unpack payload
      cases done; rfl

theorem binding_tables (ok : binding a v d = some b) : b.tables = a.tables := by
  cases d with
  | none => cases ok;rfl
  | some p =>
    cases p
    obtain ⟨_,_,done⟩ := unpack ok
    cases done;rfl

theorem Resumed.tables (ok : Resumed s x d z) : z.data.tables = s.data.tables := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,made,assigned,rfl⟩ := ok
  exact (binding_tables assigned).trans made.unchanged

theorem Advanced.cursor (ok : Advanced s i it xs d z) :
    z.find i = some {it with cursor := (Keyed.advance xs it.cursor).cursor} ∧
    ∀ j, i ≠ j → z.find j = s.find j := by
  obtain ⟨_,_,_,_,step,_,_,rfl⟩ := ok
  rw [Keyed.advance_iff.mpr step]
  exact ⟨stored _ _ _,fun _ ne => other_stored _ _ _ ne⟩
end JsProof.Test262.KeyedIterator
