import Test262DataViewByteExecute

/-! Relate each activity to a real prepared DataView access, checked
Uint8Array alias, metadata getter or local lookup. Abrupt outcomes
record the exact failure and the state after conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews
open DataViewRange (State)

inductive Completed (h : World) (s : State) : Except Failure Access → Event → World → Prop where
  | failed : Completed h s (.error why) (.failed why) {h with scope := s}
  | read : a.op.write = false → inspect a.span a.op.format h.writes = some v →
      Completed h s (.ok a) (.read a v) {h with scope := s}
  | wrote : a.update = some w →
      Completed h s (.ok a) (.wrote a w) {h with scope := s,writes := w::h.writes}

inductive Observed (h : World) : Source → Event → World → Prop where
  | call : c.plan h = some args →
      Prepares (DataViewTable.slots h.scope.heap) args.receiver c.op args.conversions h.scope
        (result,s) → Completed h s result e t →
      Observed h (.apply c) e t
  | alias : h.scope.byte localName i = some a → inspect a.span a.op.format h.writes = some v →
      Observed h (.byte localName i) (.read a v) h
  | getter : h.scope.metadata localName key = some (.ok v) →
      Observed h (.metadata localName key) (.value v) h
  | invalid : h.scope.metadata localName key = some (.error why) →
      Observed h (.metadata localName key) (.failed why) h
  | localRef : h.scope.heap.lookup localName = some v → Observed h (.name localName) (.value v) h

variable {h t : World} {s : State} {out : Except Failure Access} {e : Event} {src : Source}

theorem completed_iff : finish h s out = some (e,t) ↔ Completed h s out e t := by
  constructor
  · intro ok
    cases out with
    | error why => cases ok; exact .failed
    | ok a =>
      rw [finish] at ok
      cases write : a.op.write with
      | true =>
        rw [write] at ok
        obtain ⟨_,updated,done⟩ := Assign.bind_some_iff.mp ok
        cases done; exact .wrote updated
      | false =>
        rw [write] at ok
        obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp ok
        cases done; exact .read write seen
  · intro ok
    cases ok with
    | failed => rfl
    | read no seen => rw [finish,no,seen];rfl
    | wrote updated => rw [finish,(Access.updated updated).1,updated];rfl

theorem observed_iff : access h src = some (e,t) ↔ Observed h src e t := by
  constructor
  · intro ok
    cases src with
    | apply c =>
      rw [access] at ok
      obtain ⟨args,found,rest⟩ := Assign.bind_some_iff.mp ok
      cases eq : prepare (DataViewTable.slots h.scope.heap) args.receiver c.op args.conversions
          h.scope with
      | mk result current =>
        rw [eq] at rest
        exact .call found (prepares_iff.mp eq) (completed_iff.mp rest)
    | byte name i =>
      rw [access] at ok
      obtain ⟨a,present,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp rest
      cases done;exact .alias present seen
    | metadata localName key =>
      rw [access] at ok
      obtain ⟨res,present,done⟩ := Assign.bind_some_iff.mp ok
      cases res with
      | ok v => cases done;exact .getter present
      | error why => cases done;exact .invalid present
    | name localName =>
      rw [access] at ok
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact .localRef found
  · intro ok
    cases ok with
    | call planned prepared event =>
      rw [access,planned]
      dsimp only [Bind.bind,Option.bind]
      rw [prepares_iff.mpr prepared];exact completed_iff.mpr event
    | alias found seen =>
      rw [access,found]
      dsimp only [Bind.bind,Option.bind]
      rw [seen];rfl
    | getter present | invalid present => rw [access,present];rfl
    | localRef found => rw [access,found];rfl

theorem Observed.unique {other : Event} {u : World}
    (one : Observed h src e t) (two : Observed h src other u) : e = other ∧ t = u := by
  cases Option.some.inj ((observed_iff.mpr one).symm.trans (observed_iff.mpr two))
  exact ⟨rfl,rfl⟩

theorem accepts_same {rhs : DataViewRange.Arg} :
    e.accepts s (.same rhs) = true ↔ ∃ v, e.reply = .ok v ∧ rhs.eval s = some v := by
  constructor
  · intro yes
    unfold Event.accepts at yes
    cases got : e.reply with
    | error err =>
      rw [got] at yes
      cases err with
      | thrown v => cases v <;> cases yes
      | _ => cases yes
    | ok x =>
      rw [got] at yes
      dsimp only at yes
      cases wanted : rhs.eval s with
      | none => rw [wanted] at yes;cases yes
      | some y =>
        rw [wanted] at yes
        cases (Properties.same_iff x y).mp yes
        exact ⟨_,rfl,rfl⟩
  · rintro ⟨x,got,wanted⟩
    unfold Event.accepts
    rw [got]
    dsimp only
    rw [wanted]
    exact (Properties.same_iff x x).mpr rfl

end JsProof.Test262.DataViewBytes
