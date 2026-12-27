import Test262DataViewConversions

/-! A fresh allocation has only zero bytes. This fragment executes
a failed transfer or a zero-byte read. No successful write can supply
an observation. Metadata and aliased Uint8Array reads use distinct
brands and the same buffer capacity. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewRange
open Objects DataViews TypedArrayBrands

inductive Event where
  | failed (cause : Failure)
  | read (access : Access) (value : V)
  | metadata (key : DataViews.Getter) (value : V)
  deriving Repr, Lean.ToExpr

def Event.reply : Event → Except DataViews.Error V
  | .failed why => .error why.error
  | .read _ value | .metadata _ value => .ok value

def Event.NoWrite : Event → Prop
  | .read a v => a.op.write = false ∧ v = zeroValue a.op.format
  | _ => True

def Expect.accepts (h : State) (observed : Event) (expected : Expect) : Bool :=
  match observed.reply,expected with
  | .ok actual,.same rhs =>
    match rhs.eval h with
    | none => false
    | some v => Properties.same actual v
  | .error .typeError,.typeError | .error .rangeError,.rangeError => true
  | .error (.thrown (.object id)),.test262Error =>
    h.exceptions.any fun item => decide (item = id)
  | _,_ => false

theorem same_iff {h : State} {e : Event} {rhs : Arg} :
    (Expect.same rhs).accepts h e = true ↔ ∃ x, e.reply = .ok x ∧ rhs.eval h = some x := by
  constructor
  · intro yes
    unfold Expect.accepts at yes
    cases got : e.reply with
    | error err =>
      rw [got] at yes
      cases err with
      | thrown v => cases v <;> cases yes
      | _ => cases yes
    | ok x =>
      rw [got] at yes
      dsimp only at yes
      cases wanted : rhs.eval h with
      | none => rw [wanted] at yes;cases yes
      | some y =>
        rw [wanted] at yes
        cases (Properties.same_iff x y).mp yes
        exact ⟨_,rfl,rfl⟩
  · rintro ⟨x,got,wanted⟩
    unfold Expect.accepts
    rw [got]
    dsimp only
    rw [wanted]
    exact (Properties.same_iff x x).mpr rfl

def State.byte (h : State) (name : String) (i : Nat) : Option Access := do
  let id ← h.target name
  let .normal w := TypedArrays.validate h.heap.slots h.observe (.object id) | none
  guard (w.view.element = .uint8)
  let n ← w.length
  guard (i < n)
  return ⟨⟨false,.uint8⟩,w.view.buffer,w.view.offset+i,false,none⟩

def State.metadata (h : State) (name : String) (key : DataViews.Getter) :
    Option (Except Failure V) := do
  let id ← h.target name
  guard (DataViewTable.slots h.heap id).isSome
  return get (DataViewTable.slots h.heap) h.observe (.object id) key

def emit (h : State) (a : Access) : Option (Event × State) := do
  return (.read a (← readZero zeros a),h)

def deliver (key : DataViews.Getter) : Except Failure V → Event
  | .ok x => .metadata key x
  | .error e => .failed e

def observe (h : State) : Probe → Option (Event × State)
  | .call p => do
    let args ← p.plan h
    match prepare (DataViewTable.slots h.heap) args.receiver p.op args.conversions h with
    | (.error why,t) => some (.failed why,t)
    | (.ok a,t) => emit t a
  | .getter name key => do return (deliver key (← h.metadata name key),h)
  | .byte name i => do emit h (← h.byte name i)

inductive Observed (h : State) : Probe → Event → State → Prop where
  | abrupt : p.plan h = some args →
      Prepares (DataViewTable.slots h.heap) args.receiver p.op args.conversions h (.error why,t) →
      Observed h (.call p) (.failed why) t
  | data : p.plan h = some args →
      Prepares (DataViewTable.slots h.heap) args.receiver p.op args.conversions h (.ok a,t) →
      readZero zeros a = some x → Observed h (.call p) (.read a x) t
  | metadata : h.metadata name key = some result →
      Observed h (.getter name key) (deliver key result) h
  | alias : h.byte name i = some a → readZero zeros a = some x →
      Observed h (.byte name i) (.read a x) h

variable {h t : State} {p : Probe} {event : Event}

theorem observed_iff : observe h p = some (event,t) ↔ Observed h p event t := by
  constructor
  · intro ok
    cases p with
    | call invoke =>
      rw [observe] at ok
      obtain ⟨args,plan,rest⟩ := Assign.bind_some_iff.mp ok
      cases step : prepare (DataViewTable.slots h.heap) args.receiver invoke.op args.conversions h with
      | mk result state =>
        rw [step] at rest
        cases result with
        | error why => cases rest;exact .abrupt plan (prepares_iff.mp step)
        | ok access =>
          change emit state access = _ at rest
          rw [emit] at rest
          obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          exact .data plan (prepares_iff.mp step) read
    | getter name key =>
      rw [observe] at ok
      obtain ⟨_,member,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .metadata member
    | byte name i =>
      rw [observe] at ok
      obtain ⟨a,typed,rest⟩ := Assign.bind_some_iff.mp ok
      change emit h a = _ at rest
      rw [emit] at rest
      obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .alias typed read
  · intro done
    cases done with
    | abrupt plan step =>
      rw [observe,plan]
      dsimp only [Bind.bind,Option.bind]
      rw [prepares_iff.mpr step]
    | data plan step read =>
      rw [observe,plan]
      dsimp only [Bind.bind,Option.bind]
      rw [prepares_iff.mpr step]
      dsimp only
      rw [emit,read];rfl
    | metadata member => rw [observe,member];rfl
    | alias typed read =>
      rw [observe,typed]
      dsimp only [Bind.bind,Option.bind]
      rw [emit,read];rfl

private theorem emitted {a : Access} {x : V} (ok : readZero zeros a = some x) :
    (Event.read a x).NoWrite := by
  cases writing : a.op.write with
  | true => rw [no_store writing] at ok;cases ok
  | false =>
    have value := fresh_read (bytes := zeros) (fun _ => rfl) writing
    exact ⟨writing,Option.some.inj (ok.symm.trans value)⟩

theorem Observed.no_write (ok : Observed h p event t) : event.NoWrite := by
  cases ok with
  | abrupt => trivial
  | data _ _ read | alias _ read => exact emitted read
  | @metadata _ _ result _ => cases result <;> trivial

theorem Observed.method {i : Invoke} {a : Access} {x : V}
    (ok : Observed h (.call i) (.read a x) t) :
    DataViewTable.signature a.op ∈ Properties.standard "DataView" ∧
    ∃ bytes, t.observe a.buffer = .live bytes ∧ a.position + a.op.format.width ≤ bytes := by
  cases ok with
  | data _ ready _ =>
    rw [ready.safe.1]
    exact ⟨DataViewTable.listed _,ready.safe.2⟩

end JsProof.Test262.DataViewRange
