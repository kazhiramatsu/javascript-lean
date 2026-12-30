import Test262TemporalFieldCopySteps

/-!
Relate a whole sequence of successful with calls to lexical initialization, construction, update, assertion, and preservation of the receiver. The execution works in any heap providing the required builtins.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)
open TemporalRelations (Bound Pending Initialized Declare)
open TopLevel (Env)

structure Program where
  mutable : Bool
  name : String
  initial : Input
  original : Option (Helper × List Literal)
  tasks : List Task
  deriving Lean.ToExpr

def Program.helper (p : Program) := p.initial.family != .zonedDateTime

def before (x : Payload) : Option (Helper × List Literal) → Bool
  | none => true
  | some (fn,args) => TemporalHelpers.check x fn args

inductive Prior (x : Payload) : Option (Helper × List Literal) → Prop where
  | none : Prior x none
  | checked : TemporalHelpers.Matches x fn args → Prior x (some (fn,args))

def Program.names (p : Program) := key p.name :: labels p.tasks

def check (p : Program) : Bool :=
  match p.initial.evaluate with
  | none => false
  | some x => TemporalDay.unique p.names && !p.tasks.isEmpty &&
      before x p.original && p.tasks.all (checkTask x)

structure Executed (strict : Bool) (p : Program) (global : Object) (w z : World S) : Prop where
  program : ∃ a b h i x t,
    Declare (.script strict) p.mutable ⟨global,[]⟩ p.names a ∧
    TemporalBuiltin.Resolved strict w.heap realm.root realm.ctor (.ctor p.initial.family.name) ∧
    p.initial.Valid x ∧ w.Created realm.prototype x i t ∧
    Initialized (.script strict) p.mutable a (key p.name) i b ∧
    b.read (.script strict) (key p.name) = some (.object i) ∧ Prior x p.original ∧
    Steps strict p.mutable (key p.name) i x b t p.tasks h z ∧
    h.target = global ∧ h.read (.script strict) (key p.name) = some (.object i) ∧
    Receiver z i x
  frame : w.extendsHeap z

variable {p : Program} {strict : Bool}

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {w : World S} (g : Object),
    Home p.initial.family w → ∃ z, Executed strict p g w z

theorem prior {x v} (ok : before x v = true) : Prior x v := by
  cases v with
  | none => exact .none
  | some v => exact .checked (TemporalHelpers.matches_check ok)

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S w g pre
  unfold check at ok
  cases eq : p.initial.evaluate with
  | none => rw [eq] at ok; cases ok
  | some x =>
    rw [eq] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨uniq,_⟩,first⟩,all⟩ := ok
    obtain ⟨a,decl,pending,_,old⟩ := TemporalRelations.declare (e := ⟨g,[]⟩)
      (.script strict) p.mutable uniq (fun _ _ => rfl)
    have valid := TemporalConstruct.valid eq
    obtain ⟨i,t,_,made⟩ := World.created w realm.prototype valid.2.2.2
    have live := pre.more made.2.2.2.2.2.2
    rw [← valid.2.2.1] at live
    have ready : Receiver t i x :=
      ⟨live,⟨x,made.2.2.2.1,rfl,made.1,made.2.2.1⟩,made.2.2.2.1⟩
    obtain ⟨b,init,rest⟩ := pending.start (.script strict) i
    obtain ⟨h,z,done,target,bound,retained,tz⟩ := steps strict ready init.now rest all
    exact ⟨_,⟨⟨_,_,_,_,_,_,decl,TemporalBuiltin.resolved strict (.ctor pre.method.first),valid,made,
      init,init.now.read _,prior first,done,target.trans (init.target.trans old),bound.read _,retained⟩,
      World.append made.2.2.2.2.2.2 tz⟩⟩

theorem realized (ok : Verified strict p) :
    ∃ z, Executed strict p {} (world p.initial.family) z :=
  ok _ (home _)

end JsProof.Test262.TemporalFieldCopy
