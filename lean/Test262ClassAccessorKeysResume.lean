import Test262ClassAccessorKeysStage

/-!
A bare yield returns undefined to the driver. Its value on resumption is
the argument supplied to the next call. The class is not published while
the two computed names are suspended. A final next cannot repeat either
installation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

def literal (x : Text) : V := .primitive (.text x)
def className (declaration : Bool) := if declaration then "C_" else "C"

inductive Phase where
  | initial (h : World)
  | getter (built : Stage)
  | setter (afterGetter : Stage)
  | completed (published : Stage)

structure Reply where
  value : V := .undef
  done : Bool

def pause : Reply := {done := false}
def finished : Reply := {done := true}

structure Driver where
  declaration : Bool
  getStatic : Bool
  setStatic : Bool

def Driver.next (d : Driver) (v : V) : Phase → Option (Reply × Phase)
  | .initial h => do
    let s ← start (className d.declaration) h
    return (pause,.getter s)
  | .getter s => do
    let u ← install s d.getStatic .getter v
    return (pause,.setter u)
  | .setter u => do
    let t ← install u d.setStatic .setter v
    return (finished,.completed t.publish)
  | .completed t => some (finished,.completed t)

inductive Resume (d : Driver) (v : V) : Phase → Reply → Phase → Prop where
  | first : Started (className d.declaration) h s → Resume d v (.initial h) pause (.getter s)
  | get : Installed s d.getStatic .getter v u → Resume d v (.getter s) pause (.setter u)
  | set : Installed u d.setStatic .setter v t →
      Resume d v (.setter u) finished (.completed t.publish)
  | done : Resume d v (.completed t) finished (.completed t)

variable {d : Driver} {v : V} {before after : Phase} {reply : Reply}

theorem resume_iff :
    d.next v before = some (reply,after) ↔ Resume d v before reply after := by
  constructor
  · intro ok
    cases before with
    | initial h =>
      obtain ⟨_,first,done⟩ := unpack ok
      cases done
      exact .first (started_iff.mp first)
    | getter s =>
      obtain ⟨_,first,done⟩ := unpack ok
      cases done
      exact .get (install_iff.mp first)
    | setter u =>
      obtain ⟨_,first,done⟩ := unpack ok
      cases done
      exact .set (install_iff.mp first)
    | completed t => cases ok; exact .done
  · intro proof
    cases proof with
    | first made => exact repack (started_iff.mpr made) rfl
    | get defined => exact repack (install_iff.mpr defined) rfl
    | set defined => exact repack (install_iff.mpr defined) rfl
    | done => rfl

theorem initial_ignores (d : Driver) (h : World) (x y : V) :
    d.next x (.initial h) = d.next y (.initial h) := rfl

theorem finished_inert (d : Driver) (s : Stage) (x : V) :
    d.next x (.completed s) = some (finished,.completed s) := rfl

def Driver.run (d : Driver) (h : World) (x y : Text) : Option Stage := do
  let (_,s) ← d.next .undef (.initial h)
  let (_,u) ← d.next (literal x) s
  let (_,.completed t) ← d.next (literal y) u | none
  return t

def Generated (d : Driver) (h : World) (x y : Text) (t : Stage) :=
  ∃ s u, Resume d .undef (.initial h) pause (.getter s) ∧
    Resume d (literal x) (.getter s) pause (.setter u) ∧
    Resume d (literal y) (.setter u) finished (.completed t)

variable {h : World} {x y : Text} {t : Stage}

theorem generated_iff : d.run h x y = some t ↔ Generated d h x y t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,first,ok⟩ := unpack ok
    cases resume_iff.mp first with
    | first _ =>
      obtain ⟨⟨_,_⟩,get,ok⟩ := unpack ok
      cases resume_iff.mp get with
      | get _ =>
        obtain ⟨⟨_,_⟩,set,done⟩ := unpack ok
        cases resume_iff.mp set with
        | set _ =>
          cases done
          exact ⟨_,_,resume_iff.mp first,resume_iff.mp get,resume_iff.mp set⟩
  · rintro ⟨_,_,first,get,set⟩
    exact repack (resume_iff.mpr first) (repack (resume_iff.mpr get) (repack (resume_iff.mpr set) rfl))

theorem Generated.both (ok : Generated d h x y t) :
    ∃ s u z, Started (className d.declaration) h s ∧
      Installed s d.getStatic .getter (literal x) u ∧
      Installed u d.setStatic .setter (literal y) z ∧ t = z.publish := by
  obtain ⟨_,_,first,get,set⟩ := ok
  cases first with
  | first built =>
    cases get with
    | get installed =>
      cases set with
      | set setter => exact ⟨_,_,_,built,installed,setter,rfl⟩

theorem Generated.two_closures (ok : Generated d h x y t) :
    ∃ g s, t.after.functions = [⟨s,.setter,.empty⟩,⟨g,.getter,.empty⟩] := by
  obtain ⟨_,_,_,⟨_,_,_,rfl⟩,get,set,rfl⟩ := ok.both
  obtain ⟨g,one⟩ := get.closure
  obtain ⟨s,two⟩ := set.closure
  refine ⟨g,s,?_⟩
  dsimp only [Stage.publish,Stage.change]
  rw [two,one]
end JsProof.Test262.ClassAccessorKeys
