import Test262FunctionGateFrame

/-! A successful guard must observe a real method failure. A missing
property fails before entering a built-in. An existing property
selects the standard method on the actual receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionGate
open Objects
open Objects.FunctionGate (Method usable arrayInvalid)
open DescriptorScripts (Store V)

def accessible (h : Store) (i : ObjectId) (m : Method) :=
  match read h i m with
  | some (.object j) => j == methodId m
  | _ => false

theorem accessible_iff {h i m} : accessible h i m = true ↔
    read h i m = some (.object (methodId m)) := by
  unfold accessible
  constructor
  · intro ok
    cases got : read h i m with
    | none => rw [got] at ok; cases ok
    | some v =>
      rw [got] at ok
      cases v with
      | object j => rw [Nat.eq_of_beq_eq_true ok]
      | _ => cases ok
  · intro hit; rw [hit]; exact Nat.beq_refl _

def applyFails (args : List V) : Method → Bool
  | .apply => arrayInvalid (args.head?.getD .undef)
  | _ => false

def blocked (h : Store) (target : V) (args : List V) (m : Method) :=
  !usable active h target || applyFails args.tail m

theorem fails {h target args m} (ok : blocked h target args m = true) :
    Objects.FunctionGate.stopIfIneligible active h (args.head?.getD .undef) args.tail target m =
      some (.typeError,h) := by
  apply Objects.FunctionGate.blocked_iff.mpr
  unfold blocked at ok
  cases eligible : usable active h target with
  | false => exact .inl eligible
  | true =>
    rw [eligible] at ok
    cases m with
    | apply => exact .inr ⟨rfl,ok⟩
    | _ => cases ok

def beginCall (h : Store) (target : V) (args : List Literal) (m : Method) : Option Store := do
  let (vs,t) := arguments h args
  guard (blocked t target vs m)
  return t

def Tried (h : Store) (target : V) (args : List Literal) (m : Method) (t : Store) :=
  ∃ vs, arguments h args = (vs,t) ∧
    Objects.FunctionGate.stopIfIneligible active t (vs.head?.getD .undef) vs.tail target m =
      some (.typeError,t)

theorem tried {h target args m t} (ok : beginCall h target args m = some t) :
    Tried h target args m t := by
  unfold beginCall at ok
  cases got : arguments h args with
  | mk vs s =>
    rw [got] at ok
    obtain ⟨bad,eq⟩ := DescriptorScripts.guard_then.mp ok
    cases eq
    exact ⟨vs,got,fails bad⟩

def home (dynamic : Bool) := if dynamic then compiled else functionId

def step (h : Store) : Site → Option Store
  | .typeQuery base m expected => do
    guard (accessible h base.id m && active h (methodId m))
    guard (decide (expected = Assignments.ascii "function"))
    return h
  | .construct dyn m => do
    guard (accessible h (home dyn) m)
    guard (!Constructors.isConstructor (.method (entry m)))
    return h
  | .borrowed m x args => do
    guard (accessible h proto m && accessible h (methodId m) .call)
    let (target,s) := materialize h x
    beginCall s target args m
  | .direct base m args => do
    let fn ← read h base.id m
    match fn with
    | .primitive .undef => return (arguments h args).2
    | .object j =>
      guard (j == methodId m)
      beginCall h (.object base.id) args m
    | _ => none

inductive Passed (h : Store) : Site → Store → Prop where
  | query : read h base.id m = some (.object (methodId m)) →
      active h (methodId m) = true →
      Passed h (.typeQuery base m (Assignments.ascii "function")) h
  | construct : read h (home dyn) m = some (.object (methodId m)) →
      Constructors.Binds (Test262.Properties.standard "Function")
        ["Function","prototype",m.name] (entry m) →
      ¬ Constructors.Constructible (.method (entry m)) → Passed h (.construct dyn m) h
  | borrowed : read h proto m = some (.object (methodId m)) →
      read h (methodId m) .call = some (.object (methodId .call)) →
      materialize h x = (target,s) → Tried s target args m t → Passed h (.borrowed m x args) t
  | missing : read h base.id m = some .undef → Passed h (.direct base m args) (arguments h args).2
  | direct : read h base.id m = some (.object (methodId m)) → Tried h (.object base.id) args m t →
      Passed h (.direct base m args) t

theorem accepted {h site t} (ok : step h site = some t) : Passed h site t := by
  cases site with
  | typeQuery base m expect =>
    obtain ⟨yes,more⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨actual,eq⟩ := DescriptorScripts.guard_then.mp more
    cases eq
    cases of_decide_eq_true actual
    obtain ⟨readable,enabled⟩ := Bool.and_eq_true_iff.mp yes
    exact .query (accessible_iff.mp readable) enabled
  | construct dyn m =>
    obtain ⟨hit,more⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨_,eq⟩ := DescriptorScripts.guard_then.mp more
    cases eq
    exact .construct (accessible_iff.mp hit) (standard m) (not_constructor m)
  | borrowed m x args =>
    obtain ⟨yes,more⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    cases arg : materialize h x with
    | mk target s =>
      rw [arg] at more
      exact .borrowed (accessible_iff.mp left) (accessible_iff.mp right) arg (tried more)
  | direct base m args =>
    obtain ⟨v,hit,more⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive d =>
      cases d with
      | undef => cases more; exact .missing hit
      | _ => cases more
    | object j =>
      obtain ⟨yes,invoked⟩ := DescriptorScripts.guard_then.mp more
      rw [Nat.eq_of_beq_eq_true yes] at hit
      exact .direct hit (tried invoked)
    | _ => cases more

def run (h : Store) : List Site → Option Store
  | [] => some h
  | op :: rest => do run (← step h op) rest

inductive Completed : Store → List Site → Store → Prop where
  | done : Completed h [] h
  | next : Passed h op s → Completed s rest t → Completed h (op::rest) t

theorem completed {h todo t} (ok : run h todo = some t) : Completed h todo t := by
  induction todo generalizing h with
  | nil => cases ok; exact .done
  | cons op rest ih =>
    obtain ⟨s,got,more⟩ := Assign.bind_some_iff.mp ok
    exact .next (accepted got) (ih more)

def check (dynamic : Bool) (p : Program) :=
  (p.dynamic == dynamic) && !p.sites.isEmpty &&
    ((setup p.init).bind fun h => run h p.sites).isSome

def Verified (dynamic : Bool) (p : Program) :=
  p.dynamic = dynamic ∧ p.sites.isEmpty = false ∧
    ∃ h t, setup p.init = some h ∧ Completed h p.sites t

theorem verified {d p} (ok : check d p = true) : Verified d p := by
  unfold check at ok
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨dyn,seen⟩,ran⟩ := ok
  cases result : (setup p.init).bind fun h => run h p.sites with
  | none => rw [result] at ran; cases ran
  | some t =>
    obtain ⟨h,start,done⟩ := Assign.bind_some_iff.mp result
    exact ⟨dyn,seen,h,t,start,completed done⟩

end JsProof.Test262.FunctionGate
