import Test262ObjectCreateTailObserve

/-!
Prepare all var bindings, including the loop variables, before running
the body. Helper availability is part of the proof obligation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectCreate (World State address evaluate assign hooks postInc record quietChain)

def step (helper : Bool) (h : World) : Command → Option World
  | .ordinary c => ObjectCreate.step h c
  | .verify x field e c => do
    guard helper
    verify h x field e c
  | .branch condition x value => do
    let (v,t) ← evaluate h condition
    if ObjectBox.truth v then assign t x (flag value) else some t
  | .loop x src body => loop h x src body

def execute (helper : Bool) (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do execute helper (← step helper h c) cs

def Program.declarations (p : Program) := p.commands.filterMap Command.declaration

def Program.run (helper : Bool) (p : Program) : Option World := do
  let t ← ObjectCreate.instantiate ObjectCreate.initial p.declarations
  execute helper t p.commands

def Program.check (helper : Bool) (p : Program) : Bool :=
  p.relevant helper && (p.run helper).isSome

inductive Traversal (x : String) (src : ObjectId) (body : Loop) :
    World → Nat → List Text → World → Prop where
  | done : Traversal x src body h n [] h
  | cons : iteration h x src body n s = some t →
      Traversal x src body t (n+1) ss u → Traversal x src body h n (s::ss) u

def Step (helper : Bool) (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .ordinary c => ObjectCreate.Step h c t
  | .verify name field e c => helper = true ∧ verify h name field e c = some t
  | .branch condition x value => ∃ v s, ObjectCreate.Evaluates h condition v s ∧
      (if ObjectBox.truth v then assign s x (flag value) else some s) = some t
  | .loop x src body => ∃ i o, address h (.slot src) = some i ∧ h.node i = some o ∧
      acceptedSource h i o body = true ∧ quietChain h h.nodes.length o.prototype = true ∧
      Lineage.contains h i ObjectBox.Brand.ordinary.prototype = some true ∧
      Traversal x i body h 0 (names o) t

inductive Ran (helper : Bool) : World → List Command → World → Prop where
  | done : Ran helper h [] h
  | next : Step helper h c u → Ran helper u cs t → Ran helper h (c::cs) t

def Program.Success (helper : Bool) (p : Program) : Prop :=
  p.relevant helper = true ∧
    ∃ h t, ObjectCreate.Prepared ObjectCreate.initial p.declarations h ∧ Ran helper h p.commands t

variable {helper : Bool} {h t : World} {i : ObjectId} {c : Command} {cs : List Command}
  {n : Nat} {x : String} {body : Loop} {ks : List Text} {p : Program}

theorem walk_iff : walk h x i body n ks = some t ↔ Traversal x i body h n ks t := by
  constructor
  · induction ks generalizing h n with
    | nil => intro ok; cases ok; exact .done
    | cons k ks ih =>
      rw [walk]
      intro ok
      obtain ⟨u,one,rest⟩ := unpack ok
      exact .cons one (ih rest)
  · intro ran
    induction ran with
    | done => rfl
    | cons one _ ih => rw [walk]; exact repack one ih

theorem step_iff : step helper h c = some t ↔ Step helper h c t := by
  cases c with
  | ordinary c => exact ObjectCreate.step_iff
  | verify name field e c =>
    rw [step,Step]
    constructor
    · intro ok
      obtain ⟨_,enabled,ok⟩ := unpack ok
      exact ⟨guarded enabled,ok⟩
    · rintro ⟨rfl,ok⟩
      exact repack (x := ()) rfl ok
  | branch condition x value =>
    rw [step,Step]
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,observed,ok⟩ := unpack ok
      exact ⟨v,s,ObjectCreate.evaluate_iff.mp observed,ok⟩
    · rintro ⟨v,s,observed,ok⟩
      exact repack (ObjectCreate.evaluate_iff.mpr observed) ok
  | loop x src body =>
    rw [step,Step,loop]
    constructor
    · intro ok
      obtain ⟨i,addr,ok⟩ := unpack ok
      obtain ⟨o,node,ok⟩ := unpack ok
      obtain ⟨_,allowed,ok⟩ := unpack ok
      obtain ⟨_,silent,ok⟩ := unpack ok
      obtain ⟨inherit,path,ok⟩ := unpack ok
      obtain ⟨_,method,ok⟩ := unpack ok
      cases guarded method
      exact ⟨i,o,addr,node,guarded allowed,guarded silent,path,walk_iff.mp ok⟩
    · rintro ⟨i,o,addr,node,allowed,silent,path,ran⟩
      refine repack addr (repack node (repack (x := ()) ?_ (repack (x := ()) ?_
        (repack path (repack (x := ()) rfl (walk_iff.mpr ran))))))
      · rw [allowed]; rfl
      · rw [silent]; rfl

theorem execute_iff : execute helper h cs = some t ↔ Ran helper h cs t := by
  constructor
  · induction cs generalizing h with
    | nil => intro ok; cases ok; exact .done
    | cons c cs ih =>
      rw [execute]
      intro ok
      obtain ⟨u,one,more⟩ := unpack ok
      exact .next (step_iff.mp one) (ih more)
  · intro ran
    induction ran with
    | done => rfl
    | next one _ ih => rw [execute]; exact repack (step_iff.mpr one) ih

theorem run_iff : p.run helper = some t ↔
    ∃ h, ObjectCreate.Prepared ObjectCreate.initial p.declarations h ∧ Ran helper h p.commands t := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨u,init,steps⟩ := unpack ok
    exact ⟨u,ObjectCreate.instantiate_iff.mp init,execute_iff.mp steps⟩
  · rintro ⟨u,init,steps⟩
    exact repack (ObjectCreate.instantiate_iff.mpr init) (execute_iff.mpr steps)

theorem check_iff : p.check helper = true ↔ p.Success helper := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨seen,done⟩
    cases hit : p.run helper with
    | none => rw [hit] at done; cases done
    | some last =>
      obtain ⟨start,init,steps⟩ := run_iff.mp hit
      exact ⟨seen,start,last,init,steps⟩
  · rintro ⟨seen,start,last,init,steps⟩
    refine ⟨seen,?_⟩
    rw [run_iff.mpr ⟨start,init,steps⟩]
    rfl
end JsProof.Test262.ObjectCreateTail
