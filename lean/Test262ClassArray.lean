import Test262ClassArrayCompare

/-!
Strict and sloppy callers use the same normal write paths. A comparison
with a literal requires the helper profile. Unsupported or refused
writes stop replay before any later assertion can be considered.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

def run (cls : Layout) (f : Form) (h : World) : Command → Option World
  | .create x args => create cls f h x args
  | .same x k expected => do
    let v ← read h x k
    guard (decide (v = expected))
    return h
  | .compare x vs => compare h x vs
  | .push x v => push h x v
  | .resize x n => resize h x n
  | .snapshot x => snapshot h x

def Step (cls : Layout) (f : Form) (h t : World) : Command → Prop
  | .create x args => Created cls f h x args t
  | .same x k v => Read h x k v ∧ t = h
  | .compare x vs => Compared h x vs t
  | .push x v => Pushed h x v t
  | .resize x n => Changed h x n t
  | .snapshot x => Snapshot h x t

def execute (cls : Layout) (f : Form) (h : World) : List Command → Option World
  | [] => some h
  | x::xs => do execute cls f (← run cls f h x) xs

inductive Steps (cls : Layout) (f : Form) : World → List Command → World → Prop where
  | nil : Steps cls f h [] h
  | next : Step cls f h t x → Steps cls f t xs w → Steps cls f h (x::xs) w

def Program.run (p : Program) : Option World := do
  let (cls,h) ← prepare p.name
  execute cls p.form h p.commands

def Program.accept (helpers : Bool) (p : Program) := decide (p.compare = helpers) && p.run.isSome
def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) :=
  p.compare = helpers ∧
    ∃ cls h t, Prepared p.name cls h ∧ Steps cls p.form h p.commands t

variable {cls : Layout} {f : Form} {h t : World} {x : Command} {xs : List Command}
  {helpers : Bool} {p : Program}

theorem step_iff : run cls f h x = some t ↔ Step cls f h t x := by
  cases x with
  | create _ _ => exact create_iff
  | compare _ _ => exact compare_iff
  | push _ _ => exact push_iff
  | resize _ _ => exact resize_iff
  | snapshot _ => exact snapshot_iff
  | same _ _ _ =>
    constructor
    · intro ok
      obtain ⟨_,seen,ok⟩ := unpack ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded same)] at seen
      exact ⟨read_iff.mp seen,rfl⟩
    · rintro ⟨seen,rfl⟩
      exact repack (read_iff.mpr seen) (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)

theorem steps_iff : execute cls f h xs = some t ↔ Steps cls f h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (step_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ rest => exact repack (step_iff.mpr first) rest

theorem run_iff : p.run = some t ↔
    ∃ cls h, Prepared p.name cls h ∧ Steps cls p.form h p.commands t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ready,ran⟩ := unpack ok
    exact ⟨_,_,prepared_iff.mp ready,steps_iff.mp ran⟩
  · rintro ⟨_,_,ready,ran⟩
    exact repack (prepared_iff.mpr ready) (steps_iff.mpr ran)

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
    | some t =>
      obtain ⟨_,_,made,done⟩ := run_iff.mp ran
      exact ⟨helper,_,_,t,made,done⟩
  · rintro ⟨helper,cls,h,t,made,done⟩
    have ran : p.run = some t := run_iff.mpr ⟨cls,h,made,done⟩
    exact ⟨helper,by rw [ran];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.ClassArray
