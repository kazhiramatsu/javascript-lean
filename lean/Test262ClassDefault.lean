import Test262ClassDefaultExec

/-!
Compose every forwarding step down to the base invocation. Class
methods are strict in both Script modes. This closed grammar restricts
all outside writes to existing local slots and ordinary writable fields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

def Class.body : Class → Body
  | .base _ b => b
  | .derived _ parent _ | .bound _ parent _ => parent.body

def Class.newTarget (target : ObjectId) : Class → ObjectId
  | .base .. => target
  | .derived _ parent _ => parent.newTarget target
  | .bound id parent _ => parent.newTarget (bindTarget id parent.id target)

def Class.arguments (args : List V) : Class → Option (List V)
  | .base .. => some args
  | .derived _ parent mode => do parent.arguments (← mode.project args)
  | .bound _ parent vs => parent.arguments (vs ++ args)

theorem Creates.base_effect {cls : Class} {args : List V} {target self : ObjectId} {h w : World}
    (ran : Creates h cls args target self w) :
    ∃ supplied, cls.arguments args = some supplied ∧
      Built cls.body h supplied (cls.newTarget target) self w := by
  induction ran with
  | base _ ok => exact ⟨_,rfl,ok⟩
  | derived _ projected _ ih =>
    obtain ⟨supplied,args,done⟩ := ih
    rw [Class.arguments,Class.newTarget,Class.body]
    exact ⟨supplied,repack projected args,done⟩
  | bind _ ih => exact ih

theorem Trace.constructed {dest : Option String} {name : String} {args : List V}
    {front back : List Command} {m w : Machine}
    (steps : Trace m (front ++ .construct dest name args::back) w) :
    ∃ before after cls self h supplied, Trace m front before ∧
      before.lookup name = some cls ∧ Creates before.heap cls args cls.id self h ∧
      cls.arguments args = some supplied ∧
      Built cls.body before.heap supplied (cls.newTarget cls.id) self h ∧
      save before self h dest = some after ∧ Trace after back w := by
  obtain ⟨_,_,pre,⟨_,_,_,found,ran,store⟩,post⟩ := steps.focus
  obtain ⟨_,supplied,body⟩ := ran.base_effect
  exact ⟨_,_,_,_,_,_,pre,found,ran,supplied,body,store,post⟩

def Program.run (p : Program) := execute initial p.commands
def Program.check (_strict : Bool) (p : Program) := p.run.isSome
def Program.both (p : Program) := p.check false

def Passed (_strict : Bool) (p : Program) (t : Machine) := Trace initial p.commands t

variable {strict : Bool} {p : Program} {h : Machine}

theorem run_iff : p.run = some h ↔ Passed strict p h := execute_iff

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : Machine} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  exact pass bind comment lex read checked
end JsProof.Test262.ClassDefault
