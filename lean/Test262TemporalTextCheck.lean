import Test262TemporalTextProgram

/-!
An example with a local constructor binds the zone identifier from the
same array element. Its expected result cannot supply the date, time,
offset, calendar or zone of the parsed argument. The shared declaration
is checked before any example can run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open TemporalInvalid (Site Fixture)

def localReceiver (n : Int) (e : Example) : Option (Option ISO.Reading) :=
  match e.zone with
  | none => none
  | some id =>
    match ISO.zeroZone id with
    | some z => if validInstant n then some (some ⟨.zonedUTC n,z⟩) else none
    | none => none

def declared : Option Fixture → Option (Option ISO.Reading)
  | none => some none
  | some b => b.input.evaluate.map (fun value => some ⟨value,.utc⟩)

def receiver (p : Program) (e : Example) : Option (Option ISO.Reading) :=
  match p.action with
  | .localEquals n => localReceiver n e
  | _ => declared p.binding

def memberCall (op : TemporalInvalid.Op) : TemporalInvalid.Attempt :=
  if op = .toZonedDateTime then .plainTimeBag else .receiver

def callable (p : Program) : Bool :=
  match p.action with
  | .member f op => (memberCall op).admitted ⟨f,op⟩ p.binding
  | _ => true

def trial (p : Program) (e : Example) : Bool :=
  if e.zone.isSome = p.triples then
    match ISO.convert p.action.input e.arg, receiver p e with
    | some value,some base =>
      match p.action.perform value base with
      | some out => out.valid && observed p e out
      | none => false
    | _,_ => false
  else false

def check (helpers : Bool) (p : Program) : Bool :=
  let site := p.action.site
  decide (p.first.usesHelper = helpers) &&
  site.target.admitted && site.goal.isSome &&
  decide (site.goal = ISO.target p.action.input) &&
  decide (p.action.bound = p.binding.isSome) &&
  TemporalInvalid.prepared site p.binding && callable p &&
  decide (p.examples.length ≤ Arrays.maxLength) && !p.examples.isEmpty &&
  p.examples.all (trial p)

structure Passed (p : Program) (e : Example) (v : ISO.Reading)
    (base : Option ISO.Reading) (out : Answers) : Prop where
  tuple : e.zone.isSome = p.triples
  parsed : ISO.Parsed p.action.input e.arg v
  bound : receiver p e = some base
  answer : p.action.perform v base = some out
  valid : out.valid = true
  assertion : observed p e out = true

variable {p : Program} {e : Example} {v : ISO.Reading} {base : Option ISO.Reading} {out : Answers}

theorem passed (ok : trial p e = true) : ∃ v base out, Passed p e v base out := by
  unfold trial at ok
  split at ok <;> try cases ok
  next shape =>
    split at ok <;> try cases ok
    next input bound conversion binding =>
      split at ok <;> try cases ok
      next result answer =>
        rw [Bool.and_eq_true] at ok
        exact ⟨input,bound,result,shape,ISO.parsed conversion,binding,answer,ok.1,ok.2⟩

theorem Passed.trial (proof : Passed p e v base out) : trial p e = true := by
  obtain ⟨shape,parsed,found,answer,valid,obs⟩ := proof
  simp only [TemporalText.trial,shape,ite_true,parsed.run,found,answer,valid,obs,Bool.and_self]

theorem Passed.unique {w other y} (x : Passed p e v base out) (h : Passed p e w other y) :
    v = w ∧ base = other ∧ out = y := by
  have eq := x.parsed.unique h.parsed
  have names := Option.some.inj (x.bound.symm.trans h.bound)
  refine ⟨eq,names,?_⟩
  have left := x.answer
  rw [eq,names] at left
  exact Option.some.inj (left.symm.trans h.answer)

theorem Passed.both {f b} (x : Passed p e v (some b) out)
    (op : p.action = .both f) :
    v.payload = b.payload ∧ out = ⟨.comparison 0,some (.comparison 0)⟩ := by
  have answer := x.answer
  rw [op] at answer
  by_cases equal : v.payload = b.payload
  · have first : ISO.compareEqual v b = some (.comparison 0) :=
      ISO.comparison_iff.mpr ⟨equal,rfl⟩
    have second : ISO.compareEqual b v = some (.comparison 0) :=
      ISO.comparison_iff.mpr ⟨equal.symm,rfl⟩
    simp only [Action.perform,first,second] at answer
    cases answer
    exact ⟨equal,rfl⟩
  · have no : ISO.compareEqual v b = none := by rw [ISO.compareEqual,ite_eq_right equal]
    simp only [Action.perform,no] at answer
    cases answer

theorem Passed.helper {r fn xs} (proof : Passed p e v base out)
    (q : p.first = .helper fn xs) (hit : out.first = .value r) :
    TemporalHelpers.Matches r.payload fn xs := by
  have obs := (Bool.and_eq_true _ _).mp proof.assertion
  rw [q,hit] at obs
  exact TemporalHelpers.matches_check obs.1

end JsProof.Test262.TemporalText
