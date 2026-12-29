import Test262KeyedResumeInvoke

/-!
Bridging the generator-brand gate to arbitrary live table suffixes.
The continuation sees the latest table of the same owner, even after
further writes. Completion and brand failure preserve the other cursors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedIterator (Iterator State View iterProto nextId method defaultView canonicalView)
open KeyedTable (Brand verifyRead verify_iff bound bound_iff)
open ObjectBox (World)
open Keyed (Cursor Scan)
open Generator (Phase Located Valid)

variable {s t u : State} {i : ObjectId} {it : Iterator} {g : Located Iterator}
  {v : V} {xs : Keyed.Table} {b : Brand} {scan : Scan}

theorem canonical (found : s.find i = some it)
    (valid : Valid (slot s) it.kind (.object i) g) :
    g = ⟨i,phase it.cursor,it⟩ :=
  Objects.Completion.normal.inj ((Generator.valid_iff.mpr valid).symm.trans
    (Generator.valid_iff.mpr (ready found)))

theorem other_brand (found : s.find i = some it) (wrong : it.kind ≠ b) :
    invoke s b (.object i) = some (.typeError,s) := by
  apply invoke_iff.mpr
  refine rejected.mpr ⟨?_,rfl⟩
  rintro ⟨j,other,eq,present,same⟩
  cases eq
  cases Option.some.inj (found.symm.trans present)
  exact wrong same

theorem permanently_closed (found : s.find i = some it) (finished : it.cursor = .closed)
    (kept : u.find i = s.find i) : invoke u it.kind (.object i) = some (closed u) :=
  invoke_iff.mpr (.done (ready (kept.trans found)) finished)

theorem preserving (found : s.find i = some it)
    (table : s.data.table it.owner = some ⟨it.kind,xs⟩)
    (ran : Called s it.kind (.object i) (.normal v,t)) :
    ∃ scan, Keyed.Advanced xs it.cursor scan ∧ KeyedIterator.Packed s.data it v t.data scan ∧
      t.find i = some {it with cursor := scan.cursor} ∧ ∀ j, i ≠ j → t.find j = s.find j := by
  cases ran with
  | done valid ended =>
    cases canonical found valid
    change it.cursor = .closed at ended
    refine ⟨.done,by rw [ended];exact .closed,rfl,?_,fun _ _ => rfl⟩
    change s.find i = some {it with cursor := .closed}
    rw [found,← ended]
  | @next g _ _ _ _ valid _ current step packed =>
    cases canonical found valid
    change s.data.table it.owner = some ⟨it.kind,_⟩ at current
    cases Option.some.inj (table.symm.trans current)
    exact ⟨_,step,packed,KeyedIterator.stored _ _ _,
      fun _ ne => KeyedIterator.other_stored _ _ _ ne⟩

theorem exhausted (found : s.find i = some it)
    (table : s.data.table it.owner = some ⟨it.kind,xs⟩)
    (ran : Called s it.kind (.object i) (.normal v,t))
    (empty : Keyed.Advanced xs it.cursor .done) (kept : u.find i = t.find i) :
    invoke u it.kind (.object i) = some (closed u) := by
  obtain ⟨a,read,_,stored,_⟩ := preserving found table ran
  cases (Keyed.advance_iff.mpr read).symm.trans (Keyed.advance_iff.mpr empty)
  exact permanently_closed (it:={it with cursor := .closed}) stored rfl kept

theorem after_append (found : s.find i = some it)
    (table : s.data.table it.owner = some ⟨it.kind,xs⟩)
    (ran : Called s it.kind (.object i) (.normal v,t))
    (paused : Keyed.Advanced xs it.cursor (.yield e k)) (kept : u.find i = t.find i)
    (current : u.data.table it.owner = some ⟨it.kind,xs ++ extra⟩) :
    ∃ resumed, u.find i = some resumed ∧
      u.data.table resumed.owner = some ⟨resumed.kind,xs ++ extra⟩ ∧
      Keyed.Visits (xs ++ extra) resumed.cursor
        (Keyed.remaining xs (.openAt k) ++ Keyed.elements extra) := by
  obtain ⟨a,read,_,stored,_⟩ := preserving found table ran
  cases (Keyed.advance_iff.mpr read).symm.trans (Keyed.advance_iff.mpr paused)
  exact ⟨_,kept.trans stored,current,paused.after_yield extra⟩

/-- The old direct-call rule discards the result but allocates it.
Even on a second completion, when that rule adds a redundant copy of
the closed slot to its history, the resulting heaps and every lookup
coincide with the checked brand-aware invocation. -/
theorem old_next (bound : ObjectBox.lookup s.data.heap x = some (.object i))
    (found : s.find i = some it)
    (method : ClassBoxed.Data s.data.heap i (key "next") (.object (nextId it.kind)))
    (table : s.data.table it.owner = some ⟨it.kind,xs⟩)
    (ran : Called s it.kind (.object i) (.normal v,t)) :
    ∃ prior, KeyedIterator.Resumed s x none prior ∧ t.data = prior.data ∧
      ∀ j, t.find j = prior.find j := by
  obtain ⟨a,read,packed,stored,others⟩ := preserving found table ran
  let prior := State.store {s with data := t.data} i {it with cursor := a.cursor}
  refine ⟨prior,⟨i,it,xs,bound,found,method,table,⟨a,v,t.data,t.data,read,packed,rfl,rfl⟩⟩,rfl,?_⟩
  intro j
  by_cases eq : i = j
  · subst j
    exact stored.trans (KeyedIterator.stored _ _ _).symm
  · exact (others j eq).trans (KeyedIterator.other_stored _ _ _ eq).symm

end JsProof.Test262.KeyedResume
