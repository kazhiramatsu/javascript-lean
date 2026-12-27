import Test262TypedArrayInvocation

/-! One event per assertion and a deterministic final store. Successful
checking entails a derivation for the complete source and every argument
read by a method call. SameValue uses the canonical numeric domain, so a
negative zero cannot pass as the zero returned by a length getter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects

inductive Step : Store → Statement → Option Observation → Store → Prop where
  | bind : Store.lookup h name = none → Atom.eval h init = some (v,r) →
      Step h (.bind name init) none (r.declare name v)
  | throws : Observes h actual (.fail why) t →
      Step h (.throws actual) (some (.fail why)) t
  | same : Observes h actual (.returned v) r → Atom.eval r expected = some (v,t) →
      Step h (.same actual expected) (some (.returned v)) t

inductive Runs : Store → Program → List Observation → Store → Prop where
  | nil : Runs h [] [] h
  | cons : Step h s event r → Runs r ss trace t →
      Runs h (s :: ss) (record event trace) t

variable {h t : Store} {ss : Program} {s : Statement} {event : Option Observation}
  {trace : List Observation}

theorem step_iff : step h s = some (event,t) ↔ Step h s event t := by
  constructor
  · intro ok
    cases s with
    | bind name init =>
      rw [step] at ok
      cases fresh : h.lookup name with
      | some v => rw [fresh] at ok;cases ok
      | none =>
        rw [fresh] at ok
        dsimp only [guard,Bind.bind,Option.bind,Pure.pure] at ok
        cases val : init.eval h with
        | none => rw [val] at ok;cases ok
        | some pair =>
          obtain ⟨v,r⟩ := pair
          rw [val] at ok
          cases ok
          exact .bind fresh val
    | throws actual =>
      rw [step] at ok
      obtain ⟨⟨out,r⟩,seen,eq⟩ := Assign.bind_some_iff.mp ok
      cases out with
      | fail why => cases eq;exact .throws (observes_iff.mp seen)
      | returned v => cases eq
    | same actual expected =>
      rw [step] at ok
      obtain ⟨⟨out,r⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
      cases out with
      | fail why => cases rest
      | returned v =>
        obtain ⟨⟨u,last⟩,rhs,eq⟩ := Assign.bind_some_iff.mp rest
        dsimp only at eq
        cases matchValue : Properties.same v u with
        | false => rw [matchValue] at eq;cases eq
        | true =>
          rw [matchValue] at eq
          cases eq
          cases (Properties.same_iff v u).mp matchValue
          exact .same (observes_iff.mp seen) rhs
  · intro ok
    cases ok with
    | bind fresh val =>
      rw [step,fresh]
      dsimp only [guard,Bind.bind,Option.bind,Pure.pure]
      rw [val];rfl
    | throws out => rw [step,observes_iff.mpr out];rfl
    | same out rhs =>
      rw [step,observes_iff.mpr out]
      dsimp only [Bind.bind,Option.bind]
      rw [rhs]
      dsimp only [Bind.bind,Option.bind]
      rw [(Properties.same_iff _ _).mpr rfl];rfl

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

theorem Runs.deterministic {other : List Observation} {r : Store}
    (a : Runs h ss trace t) (b : Runs h ss other r) :
    trace = other ∧ t = r := by
  cases Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))
  exact ⟨rfl,rfl⟩

theorem Runs.event_count (ok : Runs h ss trace t) :
    trace.length = (ss.filter isObservation).length := by
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    cases first with
    | bind => exact ih
    | throws | same => exact congrArg Nat.succ ih

theorem check_iff : check ss = true ↔ ∃ observations last, Runs {} ss observations last := by
  constructor
  · intro ok
    rw [check] at ok
    cases result : run {} ss with
    | none => rw [result] at ok;cases ok
    | some pair =>
      obtain ⟨events,last⟩ := pair
      exact ⟨_,_,run_iff.mp result⟩
  · rintro ⟨events,last,steps⟩
    rw [check,run_iff.mpr steps];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body events last, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ Runs {} body events last ∧
    events.length = (body.filter isObservation).length ∧
    last.lookup "TypedArray" = some (.object abstractId) ∧
    ∀ site key e, resolve site key = some e → last.node e.id = some (.method e)

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (ok : check ss = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨events,last,ran⟩ := check_iff.mp ok
  exact ⟨a,b,ts,ss,events,last,lexedWith _ bind comment tokens strict,parsed,ran,
    ran.event_count,initial_alias _,fun _ _ _ found => method_node _ found⟩

end JsProof.Test262.TypedArrayBrands
