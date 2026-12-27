import Test262CopyExec

/-! Eliminate the evaluator's option results into explicit derivations.
Every spread produces a CopyDataProperties execution with the exact
source identity and complete event list for that source position. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Objects

variable {h t : Realm} {i : ObjectId} {v : V} {x : Input}

def Copied (h : Realm) (i : ObjectId) (v : V) (t : Realm) : Prop :=
  ∃ trace, Copy.Copies methods h i v [] trace ∧ trace.result = .normal () ∧ t = record trace

theorem copied_iff : copied h i v = some t ↔ Copied h i v t := by
  rw [copied,Assign.bind_some_iff]
  constructor
  · rintro ⟨trace,run,result⟩
    cases hit : trace.result with
    | normal value =>
      cases value
      rw [hit] at result
      exact ⟨trace,Copy.copies_iff.mp run,hit,(Option.some.inj result).symm⟩
    | _ => rw [hit] at result; cases result
  · rintro ⟨trace,run,result,rfl⟩
    exact ⟨trace,Copy.copies_iff.mpr run,by rw [result]⟩

theorem Copied.events (done : Copied h i v t) :
    ∃ trace, Copy.Copies methods h i v [] trace ∧ trace.result = .normal () ∧
      Assign.Replay (Copy.operations methods) h trace.events trace.heap ∧
      t.nodes = trace.heap.nodes ∧ t.extra.traces = trace.heap.extra.traces ++ [trace.events] := by
  obtain ⟨trace,run,result,rfl⟩ := done
  exact ⟨trace,run,result,run.replay,rfl,rfl⟩

def Step (i : ObjectId) (h : Realm) (e : Entry) (after : Realm) : Prop :=
  match e with
  | .spread x => ∃ v next, x.eval h = some (v,next) ∧ Copied next i v after
  | .define key member => define h i key member = some after

theorem entry_iff (i : ObjectId) (h : Realm) (e : Entry) (t : Realm) :
    e.eval i h = some t ↔ Step i h e t := by
  cases e with
  | define => rfl
  | spread x =>
    change (x.eval h).bind (fun (v,u) => copied u i v) = _ ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨⟨v,u⟩,run,done⟩
      exact ⟨v,u,run,copied_iff.mp done⟩
    · rintro ⟨v,u,run,done⟩
      exact ⟨(v,u),run,copied_iff.mpr done⟩

inductive Populates (i : ObjectId) : Realm → List Entry → Realm → Prop where
  | nil : Populates i start [] start
  | next : Step i start e u → Populates i u tail final → Populates i start (e :: tail) final

theorem populate_iff (i : ObjectId) (h : Realm) (entries : List Entry) (final : Realm) :
    populate i h entries = some final ↔ Populates i h entries final := by
  induction entries generalizing h with
  | nil => exact ⟨fun eq => (by cases eq; exact .nil),fun ok => by cases ok; rfl⟩
  | cons e xs ih =>
    change (e.eval i h).bind (fun t => populate i t xs) = some final ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((entry_iff _ _ _ _).mp first) ((ih _).mp rest)
    · intro steps
      cases steps with
      | next first rest => exact ⟨_,(entry_iff _ _ _ _).mpr first,(ih _).mpr rest⟩

theorem Populates.deterministic {entries : List Entry} {other : Realm}
    (left : Populates i h entries t) (right : Populates i h entries other) : t = other :=
  Option.some.inj (((populate_iff _ _ _ _).mpr left).symm.trans ((populate_iff _ _ _ _).mpr right))

def Builds (h : Realm) (entries : List Entry) (i : ObjectId) (t : Realm) : Prop :=
  i = (h.allocate {}).1 ∧ Populates i (h.allocate {}).2 entries t

theorem literal_iff (h : Realm) (es : List Entry) (i : ObjectId) (t : Realm) :
    literal h es = some (i,t) ↔ Builds h es i t := by
  change (populate (h.allocate {}).1 (h.allocate {}).2 es).bind
    (fun after => some ((h.allocate {}).1,after)) = some (i,t) ↔ _
  rw [Assign.bind_some_iff]
  constructor
  · rintro ⟨_,run,eq⟩
    cases eq
    exact ⟨rfl,(populate_iff _ _ _ _).mp run⟩
  · rintro ⟨rfl,steps⟩
    exact ⟨_,(populate_iff _ _ _ _).mpr steps,rfl⟩

theorem Builds.fresh {entries : List Entry} (done : Builds h entries i t) :
    h.node i = none ∧ (h.allocate {}).2.node i = some {} := by
  obtain ⟨rfl,_⟩ := done
  exact ⟨h.allocate_fresh _,h.node_allocate _⟩

theorem record_iff (h : Realm) (name : String) (es : List Entry) (t : Realm) :
    (Setup.record name es).eval h = some t ↔
    (h.lookup name).isNone = true ∧
      ∃ i u, Builds h es i u ∧ t = remember u name i := by
  rw [Setup.eval]
  cases found : (h.lookup name).isNone with
  | false =>
    constructor
    · intro no; cases no
    · intro no; cases no.1
  | true =>
    change (literal h es).bind (fun (id,next) => some (remember next name id)) = _ ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨⟨id,u⟩,ok,eq⟩
      exact ⟨rfl,id,u,(literal_iff _ _ _ _).mp ok,(Option.some.inj eq).symm⟩
    · rintro ⟨_,id,u,built,rfl⟩
      exact ⟨(id,u),(literal_iff _ _ _ _).mpr built,rfl⟩

inductive Prepared : Realm → List Setup → Realm → Prop where
  | nil : Prepared start [] start
  | next : Setup.eval start arg = some next → Prepared next tail final → Prepared start (arg :: tail) final

theorem setup_iff (h : Realm) (env : List Setup) (t : Realm) :
    setup h env = some t ↔ Prepared h env t := by
  induction env generalizing h with
  | nil => exact ⟨fun eq => (by cases eq; exact .nil),fun ok => by cases ok; rfl⟩
  | cons e xs ih =>
    change (e.eval h).bind (fun t => setup t xs) = some t ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .next first ((ih _).mp rest)
    · intro steps
      cases steps with
      | next first rest => exact ⟨_,first,(ih _).mpr rest⟩

end JsProof.Test262.CopyScripts
