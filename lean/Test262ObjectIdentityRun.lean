import Test262ObjectIdentityTerms

set_option backward.match.sparseCases false
namespace JsProof.Test262.ObjectIdentity
open Objects

theorem harness_agrees (a b : V) :
    Identity.same a b = true ↔ Test262.Properties.same a b = true :=
  (Identity.same_iff a b).trans (Test262.Properties.same_iff a b).symm

def checkResult (a b : V) (expected : Bool) :=
  Harness.same (.flag (Identity.same a b)) (.flag expected)

theorem result_iff (a b : V) (expected : Bool) :
    checkResult a b expected = true ↔ Identity.same a b = expected := by
  rw [checkResult,Harness.same_iff,Values.Datum.flag.injEq]

def save (h : Store) (name : String) (v : V) : Store :=
  {h with extra := {h.extra with locals := (name,v)::h.extra.locals}}

def step (h : Store) : Statement → Option Store
  | .declare x e => do
    guard (h.extra.locals.lookup x).isNone
    let (v,t) ← evaluate h e
    return save t x v
  | .check left right expected => do
    let (a,s) ← evaluate h left
    let (b,t) ← evaluate s right
    guard (checkResult a b expected)
    return t

inductive Step : Store → Statement → Store → Prop where
  | declare : (h.extra.locals.lookup x).isNone = true → Evaluated h e v t →
      Step h (.declare x e) (save t x v)
  | check : Evaluated h left a s → Evaluated s right b t → Identity.same a b = expected →
      Step h (.check left right expected) t

theorem step_iff {h t : Store} {stmt : Statement} : step h stmt = some t ↔ Step h stmt t := by
  constructor
  · intro ok
    cases stmt with
    | declare =>
      obtain ⟨allowed,init⟩ := DescriptorScripts.guard_then.mp ok
      obtain ⟨⟨v,u⟩,result,done⟩ := Assign.bind_some_iff.mp init
      cases done
      exact .declare allowed (evaluated result)
    | check =>
      obtain ⟨⟨a,s⟩,left,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨b,u⟩,right,last⟩ := Assign.bind_some_iff.mp more
      obtain ⟨tested,done⟩ := DescriptorScripts.guard_then.mp last
      cases done
      exact .check (evaluated left) (evaluated right) ((result_iff ..).mp tested)
  · intro ok
    cases ok with
    | declare fresh init =>
      exact DescriptorScripts.guard_then.mpr ⟨fresh,Assign.bind_some_iff.mpr ⟨_,init.run,rfl⟩⟩
    | check left right result =>
      exact Assign.bind_some_iff.mpr ⟨_,left.run,Assign.bind_some_iff.mpr ⟨_,right.run,
        DescriptorScripts.guard_then.mpr ⟨(result_iff ..).mpr result,rfl⟩⟩⟩

def observation : Statement → Bool
  | .check .. => true
  | _ => false

def run : Store → List Statement → Option Store
  | h,[] => some h
  | h,c::cs => do run (← step h c) cs

inductive Steps : Store → List Statement → Store → Prop where
  | nil : Steps h [] h
  | more : Step h c t → Steps t cs u → Steps h (c::cs) u

theorem run_iff {h t : Store} {p : List Statement} :
    run h p = some t ↔ Steps h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ObjectIdentity
