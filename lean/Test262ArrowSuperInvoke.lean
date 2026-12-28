import Test262ArrowSuperRealm

/-!
SuperCall uses the existing order for superclass lookup, argument evaluation,
IsConstructor, Construct, BindThisValue and InitializeInstanceElements.
Replace only the superclass body with the existing counter increment. A failed
write to the initialized lexical this binding retains the post-Construct world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowSuper
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn flag)
open ObjectBox (World Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open SuperCalls (Why Plan Receipt)

/-- This frame identifies the same this binding before and after
initialization. The mutable binding lives in the World. Creating an arrow
does not read it. newTarget is fixed at derived constructor entry. -/
structure Constructor where
  classes : Classes
  newTarget : ObjectId

inductive Frame where
  | constructor (c : Constructor)
  | arrow (outer : Frame)

def Frame.find : Frame → Constructor
  | .constructor c => c
  | .arrow outer => outer.find

def Frame.wrap : Nat → Frame → Frame
  | 0,f => f
  | n+1,f => .arrow (wrap n f)

theorem lexical (n : Nat) (f : Frame) : (f.wrap n).find = f.find := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def Classes.frame (g : Classes) : Frame := .constructor ⟨g,g.child.ctor⟩

def Constructor.plan (c : Constructor) : Plan :=
  {child := c.classes.child, parent := c.classes.base.ctor, target := c.newTarget,
   args := .given [], body := .empty}

def construct (c : Constructor) (h : World) (callee : ObjectId) (args : List V)
    (target : ObjectId) : SuperCalls.Answer ObjectId :=
  if callee = c.classes.base.ctor then
    match ClassDefault.base .count h args target with
    | some (i,w) => (.ok i,w)
    | none => (.error .unsupported,h)
  else (.error .unsupported,h)

theorem construct_iff {c h callee args target i u} :
    construct c h callee args target = (.ok i,u) ↔
      callee = c.classes.base.ctor ∧ ClassDefault.Built .count h args target i u := by
  constructor
  · intro ok
    rw [construct] at ok
    split at ok
    · cases trace : ClassDefault.base .count h args target with
      | none => rw [trace] at ok; cases ok
      | some pair =>
        obtain ⟨j,t⟩ := pair
        rw [trace] at ok
        cases ok
        exact ⟨by assumption,ClassDefault.built_iff.mp trace⟩
    · cases ok
  · rintro ⟨rfl,ran⟩
    rw [construct,ite_eq_left rfl,ClassDefault.built_iff.mpr ran]

def Constructor.ops (c : Constructor) : SuperCall.Ops World Why ObjectId (List V) ObjectId :=
  {c.plan.ops with construct := construct c}

def invoke (f : Frame) (h : World) :=
  SuperCall.run f.find.ops f.find.newTarget h

def Invoked (f : Frame) (h : World) :=
  SuperCall.Evaluates f.find.ops f.find.newTarget h

theorem invoke_iff {f h out} : invoke f h = out ↔ Invoked f h out := SuperCall.run_iff

theorem lexical_invoke (f : Frame) (n h) : invoke (f.wrap n) h = invoke f h := by
  unfold invoke
  rw [lexical]

theorem success {f h i u} (ok : Invoked f h (.normal i,u)) :
    ∃ callee t, f.find.plan.lookup h = (.ok callee,h) ∧
      callee = f.find.classes.base.ctor ∧
      ClassDefault.Built .count h [] f.find.newTarget i t ∧
      SuperCalls.bindThis t i = (.ok (),u) ∧
      ObjectBox.lookup u Delete.thisName = some (.object i) := by
  cases ok with
  | normal found args can built bound done =>
    dsimp only [Constructor.ops,Constructor.plan,SuperCalls.Plan.ops,SuperCalls.Arguments.evaluate]
      at args built bound done
    cases args
    cases done
    obtain ⟨eq,ran⟩ := construct_iff.mp built
    have same : ∀ c h callee z, SuperCalls.Plan.lookup c h = (.ok callee,z) → z = h := by
      intro c h callee z read
      unfold SuperCalls.Plan.lookup at read
      cases node : h.node c.child.ctor with
      | none => rw [node] at read; cases read
      | some obj =>
        obtain ⟨proto,extensible,props⟩ := obj
        rw [node] at read
        cases proto with
        | none => cases read
        | some x =>
          change (if x == c.parent || decide (some x = c.parse) then
            (Except.ok x,h) else (.error Why.unsupported,h)) = (.ok callee,z) at read
          cases gate : (x == c.parent || decide (some x = c.parse)) <;>
            rw [gate] at read <;> cases read
          rfl
    cases same _ _ _ _ found
    refine ⟨_,_,found,eq,ran,bound,?_⟩
    unfold SuperCalls.bindThis at bound
    split at bound
    · cases bound
    · cases bound; rfl

/-- BindThisValue is performed *after* the base class's increment
and allocation. Nothing rolls either of those effects back. -/
theorem repeated {f h callee i u old}
    (found : f.find.plan.lookup h = (.ok callee,h))
    (selected : callee = f.find.classes.base.ctor)
    (allocated : ClassDefault.Built .count h [] f.find.newTarget i u)
    (ready : ObjectBox.lookup u Delete.thisName = some old) :
    invoke f h = (.stopped .bindThis .reference,u) := by
  have gate : f.find.plan.constructor callee = true := by
    cases selected
    change (if f.find.classes.base.ctor == f.find.classes.base.ctor then true else false) = true
    have eq : ∀ n : Nat, (n == n) = true := Nat.beq_refl
    rw [eq]; rfl
  exact invoke_iff.mpr (.binding found rfl gate
    (construct_iff.mpr ⟨selected,allocated⟩) (SuperCalls.already_bound ready i))

end JsProof.Test262.ArrowSuper
