import Test262ForwardReceiverScope

/-! Harness checks are ordered. Looking up a property on the original
primitive allocates a new wrapper, leaving any receiver returned by the
callee intact. Test262 assert requires the Boolean value true. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardReceiver
open Objects
open DescriptorScripts (Store V bindName)
open Values (Datum)

def base (h : Store) : Base → Option V
  | .global => some (.object global)
  | .binding x => DescriptorScripts.lookup h x

def lookupBase (h : Store) : V → Option (ObjectId × Store)
  | .object i => some (i,h)
  | v => do
    let (.normal i,t) ← box h v | none
    return (i,t)

def observe (h : Store) (b : Base) (k : Option String) : Option (V × Store) := do
  let v ← base h b
  match k with
  | none => return (v,h)
  | some name =>
    let (i,s) ← lookupBase h v
    let (.normal y,t) ← Objects.get BoundInvocation.deny s i (.string (Assignments.ascii name)) v
      s.nodes.length | none
    return (y,t)

theorem receiver_preserved {h t : Store} {b : Base} {k : String} {v : V}
    (hit : observe h b (some k) = some (v,t)) :
    ∃ original i s, base h b = some original ∧ lookupBase h original = some (i,s) ∧
      Objects.Get BoundInvocation.deny s i (.string (Assignments.ascii k)) original s.nodes.length
        (.normal v,t) := by
  obtain ⟨x,first,more⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨i,s⟩,second,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨r,_⟩,read,endStep⟩ := Assign.bind_some_iff.mp last
  cases r with
  | normal => cases endStep; exact ⟨x,i,s,first,second,Objects.get_iff.mpr read⟩
  | _ => cases endStep

def display (q : Observation) (h : Store) (v : V) : V :=
  if q.typeof then .primitive (.text (Assignments.ascii (DescriptorScripts.typeofValue h v)))
  else v

def inspectOne (h : Store) (q : Observation) : Option Store := do
  let (v,t) ← observe h q.base q.key
  guard (Test262.Properties.same (display q t v) (.primitive q.expected))
  return t

def inspectAll (h : Store) : List Observation → Option Store
  | [] => some h
  | q :: qs => do
    let t ← inspectOne h q
    inspectAll t qs

inductive Observed : Store → List Observation → Store → Prop where
  | done : Observed h [] h
  | next {h : Store} {q : Observation} {v : V} {t : Store} {rest : List Observation} {s : Store} : observe h q.base q.key = some (v,t) →
      display q t v = .primitive q.expected → Observed t rest s → Observed h (q::rest) s

theorem inspect_iff {h t : Store} {qs : List Observation} :
    inspectAll h qs = some t ↔ Observed h qs t := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro eq; cases eq; exact .done
    · intro ok; cases ok; rfl
  | cons q qs ih =>
    constructor
    · intro ok
      obtain ⟨s,checkOne,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨v,u⟩,step,last⟩ := Assign.bind_some_iff.mp checkOne
      obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp last
      cases eq
      exact .next step ((Test262.Properties.same_iff _ _).mp same) (ih.mp rest)
    · intro proof
      cases proof with
      | @next _ _ v u _ _ step same rest =>
        have one : inspectOne h q = some u := by
          have ok := (Test262.Properties.same_iff _ _).mpr same
          exact Assign.bind_some_iff.mpr ⟨_,step,DescriptorScripts.guard_then.mpr ⟨ok,rfl⟩⟩
        exact Assign.bind_some_iff.mpr ⟨_,one,ih.mpr rest⟩

-- PutValue on a fresh unresolvable reference in a Script. Strict
-- mode would throw ReferenceError. Only successful Scripts qualify.
-- The later lookup must read the stored value from the same global.
def globalWrite (strict : Bool) (h : Store) (x : String) (v : V) : Option Store := do
  guard (!strict)
  let key := Objects.Key.string (Assignments.ascii x)
  let (.normal true,s) ← Objects.set BoundInvocation.deny h global key v (.object global)
    h.nodes.length | none
  let (.normal y,t) ← Objects.get BoundInvocation.deny s global key (.object global)
    s.nodes.length | none
  guard (Test262.Properties.same y v)
  return t

theorem recorded {strict h x v t} (ok : globalWrite strict h x v = some t) :
    strict = false ∧ ∃ s, Objects.Set BoundInvocation.deny h global (.string (Assignments.ascii x))
        v (.object global) h.nodes.length (.normal true,s) ∧
      Objects.Get BoundInvocation.deny s global (.string (Assignments.ascii x))
        (.object global) s.nodes.length (.normal v,t) := by
  obtain ⟨sloppy,tail⟩ := DescriptorScripts.guard_then.mp ok
  rw [Bool.not_eq_true'] at sloppy
  obtain ⟨⟨r,s⟩,first,rest⟩ := Assign.bind_some_iff.mp tail
  cases r with
  | normal success =>
    cases success with
    | false => cases rest
    | true =>
      obtain ⟨⟨out,_⟩,second,done⟩ := Assign.bind_some_iff.mp rest
      cases out with
      | normal y =>
        obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp done
        cases eq
        cases (Test262.Properties.same_iff _ _).mp same
        exact ⟨sloppy,s,Objects.set_iff.mpr first,Objects.get_iff.mpr second⟩
      | _ => cases done
  | _ => cases rest

def prepare (strict : Bool) (p : Program) : Option Store := do
  let h ← setup p
  match p.invoke.target.origin with
  | .implicitGlobal x => globalWrite strict h x (.object callee)
  | _ => return h

def finish (strict : Bool) (p : Program) (h : Store) (v : V) : Option Store :=
  match p.invoke.target.origin,p.invoke.result with
  | .implicitGlobal _,some x => do
    let t ← globalWrite strict h x v
    -- Record the verified binding projection for subsequent reads.
    return bindName t x v
  | .implicitGlobal _,none => none
  | _,some x => some (bindName h x v)
  | _,none => some h

theorem implicit_sloppy {p : Program} {x : String} {strict h}
    (source : p.invoke.target.origin = .implicitGlobal x)
    (ok : prepare strict p = some h) : strict = false := by
  obtain ⟨s,_,step⟩ := Assign.bind_some_iff.mp ok
  rw [source] at step
  exact (recorded step).1

def run (strict : Bool) (p : Program) : Option Store := do
  let h ← prepare strict p
  let x ← argument h p.invoke.arg
  let (.normal v,t) ← dispatch strict p.invoke.target h x p.invoke.method | none
  let s ← finish strict p t v
  inspectAll s p.checks

def Ran (strict : Bool) (p : Program) (u : Store) : Prop :=
  ∃ h x v t s, prepare strict p = some h ∧ argument h p.invoke.arg = some x ∧
    Returned strict p.invoke.target h x v t ∧ finish strict p t v = some s ∧
    Observed s p.checks u

theorem run_iff {strict : Bool} {p : Program} {u : Store} :
    run strict p = some u ↔ Ran strict p u := by
  constructor
  · intro ok
    obtain ⟨h,beginning,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨x,val,step⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨r,t⟩,hit,last⟩ := Assign.bind_some_iff.mp step
    cases r with
    | normal =>
      obtain ⟨s,assigned,checked⟩ := Assign.bind_some_iff.mp last
      exact ⟨h,x,_,t,s,beginning,val,dispatch_iff.mp hit,assigned,inspect_iff.mp checked⟩
    | _ => cases last
  · rintro ⟨h,x,v,t,s,start,val,hit,assigned,done⟩
    exact Assign.bind_some_iff.mpr ⟨_,start,Assign.bind_some_iff.mpr ⟨_,val,
      Assign.bind_some_iff.mpr ⟨_,dispatch_iff.mpr hit,
        Assign.bind_some_iff.mpr ⟨_,assigned,inspect_iff.mpr done⟩⟩⟩⟩

def check (dynamic both : Bool) (p : Program) : Bool :=
  (p.dynamic == dynamic) && !(p.checks.isEmpty) &&
    (run false p).isSome && (!both || (run true p).isSome)

theorem justified {dynamic both : Bool} {p : Program}
    (ok : check dynamic both p = true) (strict : Bool) (allowed : both = true ∨ strict = false) :
    p.dynamic = dynamic ∧ p.checks.isEmpty = false ∧ ∃ t, Ran strict p t := by
  unfold check at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨dyn,seen⟩,sloppy⟩,also⟩ := ok
  refine ⟨dyn,seen,?_⟩
  have available : (run strict p).isSome = true := by
    cases strict with
    | false => exact sloppy
    | true =>
      rcases allowed with rfl | impossible
      · exact also
      · cases impossible
  cases result : run strict p with
  | none => rw [result] at available; cases available
  | some t => exact ⟨t,run_iff.mp result⟩

end JsProof.Test262.ForwardReceiver
