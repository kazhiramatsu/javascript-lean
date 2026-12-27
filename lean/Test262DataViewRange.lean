import Test262DataViewExecute

/-! Deterministic, ordered script execution with a retained state after
each assertion, including caught abrupt completions. The range profile
admits no host operations. Its companion may select a separate host. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewRange
open Objects DataViews

inductive Step (h : State) : Statement → Option Event → State → Prop where
  | bind : h.bind name init true = some t → Step h (.bind name init) none t
  | assign : h.bind name init false = some t → Step h (.assign name init) none t
  | detach {id : ObjectId} : h.buffer ref = some id → h.detach id = some t → Step h (.detach ref) none t
  | observe : Observed h probe e t → expected.accepts t e = true →
      Step h (.observe probe expected) (some e) t

inductive Runs : State → Program → List Event → State → Prop where
  | nil : Runs h [] [] h
  | cons : Step h s event t → Runs t rest events u →
      Runs h (s :: rest) (record event events) u

variable {h t u : State} {s : Statement} {out : Option Event} {ss : Program}
  {trace : List Event} {host : Bool}

theorem step_iff : step h s = some (out,t) ↔ Step h s out t := by
  constructor
  · intro ok
    cases s with
    | bind name init =>
      rw [step] at ok
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact .bind found
    | assign name init =>
      rw [step] at ok
      obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact .assign found
    | detach ref =>
      rw [step] at ok
      obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,removed,done⟩ := Assign.bind_some_iff.mp rest
      cases done;exact .detach found removed
    | observe p expected =>
      rw [step] at ok
      obtain ⟨⟨x,current⟩,eval,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only [guard] at rest
      cases valid : expected.accepts current x with
      | true =>
        rw [valid] at rest
        cases rest;exact .observe (observed_iff.mp eval) valid
      | false => rw [valid] at rest;cases rest
  · intro done
    cases done with
    | bind found | assign found => rw [step,found];rfl
    | detach found removed =>
      rw [step,found]
      dsimp only [Bind.bind,Option.bind]
      rw [removed];rfl
    | observe eval accepted =>
      rw [step,observed_iff.mpr eval]
      dsimp only [Bind.bind,Option.bind]
      rw [accepted];rfl

theorem run_iff : run h ss = some (trace,t) ↔ Runs h ss trace t := by
  constructor
  · induction ss generalizing h trace with
    | nil => intro eq;cases eq;exact .nil
    | cons s ss ih =>
      intro eq
      rw [run] at eq
      obtain ⟨⟨observed,r⟩,first,rest⟩ := Assign.bind_some_iff.mp eq
      obtain ⟨⟨events,last⟩,suffix,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .cons (step_iff.mp first) (ih suffix)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih =>
      rw [run,step_iff.mpr first]
      dsimp only [Bind.bind,Option.bind]
      rw [ih];rfl

theorem Runs.unique {other : List Event} (one : Runs h ss trace t)
    (two : Runs h ss other u) : trace = other ∧ t = u := by
  cases Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))
  exact ⟨rfl,rfl⟩

theorem Runs.count (ok : Runs h ss trace t) :
    trace.length = (ss.filter observation).length := by
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    cases first with
    | bind | assign | detach => exact ih
    | observe => exact congrArg Nat.succ ih

theorem Runs.observed (ok : Runs h ss trace t) {x : Event} (member : x ∈ trace) :
    ∃ before p after expected, Statement.observe p expected ∈ ss ∧
      Observed before p x after ∧ expected.accepts after x = true := by
  induction ok with
  | nil => cases member
  | cons first _ ih =>
    cases first with
    | bind | assign | detach =>
      obtain ⟨_,_,_,_,present,run,result⟩ := ih member
      exact ⟨_,_,_,_,.tail _ present,run,result⟩
    | observe checked passed =>
      cases member with
      | head => exact ⟨_,_,_,_,.head _,checked,passed⟩
      | tail _ next =>
        obtain ⟨_,_,_,_,present,run,result⟩ := ih next
        exact ⟨_,_,_,_,.tail _ present,run,result⟩

theorem Runs.no_write (ok : Runs h ss trace t) {x : Event} (member : x ∈ trace) : x.NoWrite := by
  obtain ⟨_,_,_,_,_,run,_⟩ := ok.observed member
  exact run.no_write

theorem Runs.uniform (ok : Runs h ss trace t) {a : Access} {x : TypedArrayBrands.V}
    (seen : Event.read a x ∈ trace) {bytes : Bytes} (empty : ∀ j, bytes a.buffer j = 0) :
    readZero bytes a = some x := by
  obtain ⟨readOnly,value⟩ := ok.no_write seen
  rw [fresh_read empty readOnly,value]

structure Verified (host : Bool) (p : Program) (events : List Event) (last : State) : Prop where
  linked : requiresHost p = host
  nonempty : p.any observation = true
  execution : Runs {} p events last

theorem verified_iff : checked host ss = true ↔ ∃ events last, Verified host ss events last := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨linked,has⟩,yes⟩
    cases result : run {} ss with
    | none => rw [result] at yes;cases yes
    | some pair =>
      obtain ⟨seen,last⟩ := pair
      exact ⟨_,_,linked,has,run_iff.mp result⟩
  · rintro ⟨_,_,ok⟩
    exact ⟨⟨ok.linked,ok.nonempty⟩,by rw [run_iff.mpr ok.execution];rfl⟩

private theorem any_iff {f : Statement → Bool} {xs : Program} :
    xs.any f = true ↔ ∃ s ∈ xs, f s = true := by
  induction xs with
  | nil =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,empty,_⟩;cases empty
  | cons x xs ih =>
    change (f x || xs.any f) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (head | ⟨st,mem,yes⟩)
      · exact ⟨_,.head _,head⟩
      · exact ⟨_,.tail _ mem,yes⟩
    · rintro ⟨st,mem,yes⟩
      cases mem with
      | head => exact .inl yes
      | tail _ later => exact .inr ⟨_,later,yes⟩

theorem Verified.required (ok : Verified true ss trace t) :
    ∃ buffer, Statement.detach buffer ∈ ss := by
  obtain ⟨s,member,yes⟩ := any_iff.mp ok.linked
  cases s with
  | detach buffer => exact ⟨_,member⟩
  | _ => cases yes

theorem Verified.local_only (ok : Verified false ss trace t) (buffer : BufferRef) :
    Statement.detach buffer ∉ ss := by
  intro member
  have yes : ss.any hostOperation = true := any_iff.mpr ⟨_,member,rfl⟩
  cases ok.linked.symm.trans yes

def PassWith (host strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body events last, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ Verified host body events last

def Pass := PassWith false

theorem pass_with_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : checked host program = true) (strict : Bool) : PassWith host strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,done⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_with_cut bind comment tokens parsed ok strict

end JsProof.Test262.DataViewRange
