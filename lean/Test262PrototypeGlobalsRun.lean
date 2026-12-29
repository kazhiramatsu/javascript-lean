import Test262PrototypeGlobalsEval

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGlobals
open Objects
open Values (Text)
open DescriptorScripts (V)

inductive Statement where
  | alias (x : String) (e : Expression)
  | put (base : Path) (k : Text) (v : Atom)
  | expect (negate : Bool) (lhs rhs : Expression)
  | raises (callee : Path) (args : List Atom)
  deriving Repr, Lean.ToExpr

structure Program where
  code : List Statement
  deriving Repr, Lean.ToExpr

def bindName (h : World) (x : String) (v : V) : World :=
  {h with extra := {h.extra with locals := (x,v)::h.extra.locals}}

def normal (h : World) (e : Expression) : Option (V × World) := do
  let (.normal v,t) ← eval h e | none
  return (v,t)

theorem normal_iff {h t : World} {e : Expression} {v : V} :
    normal h e = some (v,t) ↔ eval h e = some (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,done,eq⟩ := Assign.bind_some_iff.mp ok
    cases c <;> cases eq
    exact done
  · intro ok
    exact Assign.bind_some_iff.mpr ⟨(.normal v,t),ok,rfl⟩

def step (h : World) : Statement → Option World
  | .alias x e => do
    guard (h.extra.locals.lookup x).isNone
    let (v,t) ← normal h e
    return bindName t x v
  | .put p k v => assign h p k v
  | .expect neg left right => do
    let (a,t) ← normal h left
    let (b,u) ← normal t right
    guard (Test262.Properties.same a b != neg)
    return u
  | .raises p args => do
    let (.typeError,t) ← apply h p args | none
    return t

def Step (h : World) (stmt : Statement) (u : World) : Prop :=
  match stmt with
  | .alias x e => (h.extra.locals.lookup x).isNone = true ∧
      ∃ v t, eval h e = some (.normal v,t) ∧ u = bindName t x v
  | .put p k v => Assigned h p k v u
  | .expect neg left right =>
    ∃ a t b, eval h left = some (.normal a,t) ∧ eval t right = some (.normal b,u) ∧
      (Test262.Properties.same a b != neg) = true
  | .raises p args =>
    ∃ ref vs, resolve h p = some ref ∧ args.mapM (atom h) = some vs ∧
      ordinaryCall h ref vs = some (.typeError,u)

theorem step_iff {h u : World} {stmt : Statement} :
    step h stmt = some u ↔ Step h stmt u := by
  cases stmt with
  | put => exact assigned_iff
  | alias x e =>
    constructor
    · intro ok
      obtain ⟨fresh,next⟩ := DescriptorScripts.guard_then.mp ok
      obtain ⟨⟨v,t⟩,got,eq⟩ := Assign.bind_some_iff.mp next
      cases eq
      exact ⟨fresh,v,t,normal_iff.mp got,rfl⟩
    · rintro ⟨fresh,v,t,got,rfl⟩
      exact DescriptorScripts.guard_then.mpr ⟨fresh,
        Assign.bind_some_iff.mpr ⟨(v,t),normal_iff.mpr got,rfl⟩⟩
  | expect neg left right =>
    constructor
    · intro ok
      obtain ⟨⟨a,t⟩,first,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨b,v⟩,second,last⟩ := Assign.bind_some_iff.mp more
      obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp last
      cases eq
      exact ⟨a,t,b,normal_iff.mp first,normal_iff.mp second,yes⟩
    · rintro ⟨a,t,b,first,second,yes⟩
      exact Assign.bind_some_iff.mpr ⟨(a,t),normal_iff.mpr first,Assign.bind_some_iff.mpr
        ⟨(b,u),normal_iff.mpr second,DescriptorScripts.guard_then.mpr ⟨yes,rfl⟩⟩⟩
  | raises p args =>
    constructor
    · intro ok
      obtain ⟨⟨c,t⟩,got,eq⟩ := Assign.bind_some_iff.mp ok
      cases c <;> cases eq
      exact applied_iff.mp got
    · intro ok
      exact Assign.bind_some_iff.mpr ⟨(.typeError,u),applied_iff.mpr ok,rfl⟩

def run : World → List Statement → Option World
  | h,[] => some h
  | h,c::cs => do run (← step h c) cs

inductive Steps : World → List Statement → World → Prop where
  | nil : Steps h [] h
  | more : Step h c t → Steps t cs u → Steps h (c::cs) u

theorem run_iff {h t : World} {p : List Statement} :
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

def observation : Statement → Bool
  | .expect .. | .raises .. => true
  | _ => false

def check (p : Program) :=
  p.code.any observation && (run initial p.code).isSome

def Verified (p : Program) :=
  p.code.any observation = true ∧ ∃ h, Steps initial p.code h

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  unfold check Verified
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  constructor
  · intro ok
    cases ran : run initial p.code with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp ran⟩
  · rintro ⟨t,steps⟩
    rw [run_iff.mpr steps]
    rfl

theorem verified {p : Program} (ok : check p = true) : Verified p := check_iff.mp ok

end JsProof.Test262.PrototypeGlobals
