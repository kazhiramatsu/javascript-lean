import SuperCall

/-! Closed derived constructor with one super call, a direct parent that
returns implicitly and no declared fields. Receiver identities occupy a
separate space indexed by the externally supplied allocation number.
They cannot alias a pre-existing argument object. -/
set_option backward.match.sparseCases false

namespace JsProof.SuperCall

inductive Class where
  | parent | child
  deriving Repr, DecidableEq

structure Instance where
  newTarget : Class
  allocation : Nat
  deriving Repr, DecidableEq

structure Frame (S : Type) where
  store : S
  calls : Nat := 0
  bound : Option Instance := none
  initialized : Bool := false
  deriving Repr, DecidableEq

variable {S E A : Type}

structure Closed (S E A : Type) where
  typeError : E
  arguments : S → Reply S E A
  parent : S → A → Reply S E Unit

def Closed.ops (c : Closed S E A) (allocation : Nat) :
    Ops (Frame S) E Class A Instance where
  lookup f := (.ok .parent,f)
  arguments f :=
    let (r,s) := c.arguments f.store
    (r,{f with store := s})
  constructor _ := true
  typeError := c.typeError
  construct f fn args target :=
    match fn with
    | .parent =>
      let (r,s) := c.parent f.store args
      (match r with
       | .ok () => .ok ⟨target,allocation⟩
       | .error e => .error e,
       {f with store := s,calls := f.calls+1})
    | .child => (.error c.typeError,f)
  bindThis f v :=
    match f.bound with
    | none => (.ok (),{f with bound := some v})
    | some _ => (.error c.typeError,f)
  elements f _ := (.ok (),{f with initialized := true})

def start (s : S) : Frame S := {store := s}

def returned (s : S) (n : Nat) : Receipt (Frame S) E Instance :=
  let v : Instance := ⟨.child,n⟩
  (.normal v,⟨s,1,some v,true⟩)

def Closed.Runs (c : Closed S E A) (s : S) (n : Nat) (out : Receipt (Frame S) E Instance) :=
  Evaluates (c.ops n) .child (start s) out

variable {c : Closed S E A} {s t u : S} {e : E} {args : A}

theorem Closed.arguments_error (failed : c.arguments s = (.error e,t)) (n : Nat) :
    c.Runs s n (.stopped .arguments e,start t) := by
  apply run_iff.mp
  simp only [run,Closed.ops,start,failed]

theorem Closed.parent_error (ready : c.arguments s = (.ok args,t))
    (failed : c.parent t args = (.error e,u)) (n : Nat) :
    c.Runs s n (.stopped .construct e,{store := u,calls := 1}) := by
  apply run_iff.mp
  simp only [run,Closed.ops,start,ready,failed]

theorem Closed.success (ready : c.arguments s = (.ok args,t))
    (done : c.parent t args = (.ok (),u)) (n : Nat) :
    c.Runs s n (returned u n) := by
  apply run_iff.mp
  simp only [run,Closed.ops,start,ready,done,returned]

theorem Closed.arguments_iff (n : Nat) :
    c.Runs s n (.stopped .arguments e,start t) ↔ c.arguments s = (.error e,t) := by
  refine ⟨?_,fun arg => Closed.arguments_error arg n⟩
  intro run
  cases run with
  | arguments found stop =>
    cases found
    change (c.ops n).arguments (start s) = _ at stop
    exact congrArg (fun r => (r.1,r.2.store)) stop

theorem Closed.success_iff (n : Nat) :
    c.Runs s n (returned u n) ↔
      ∃ args t, c.arguments s = (.ok args,t) ∧ c.parent t args = (.ok (),u) := by
  constructor
  · intro ok
    cases arg : c.arguments s with
    | mk reply t =>
      cases reply with
      | error e => cases Evaluates.deterministic ok (Closed.arguments_error arg n)
      | ok args =>
        cases base : c.parent t args with
        | mk result after =>
          cases result with
          | error e => cases Evaluates.deterministic ok (Closed.parent_error arg base n)
          | ok resultUnit =>
            cases resultUnit
            have eq := Evaluates.deterministic ok (Closed.success arg base n)
            have same := congrArg (fun r => r.2.store) eq
            change u = after at same
            cases same
            exact ⟨args,t,rfl,base⟩
  · rintro ⟨args,t,ready,done⟩
    exact Closed.success ready done n

end JsProof.SuperCall
