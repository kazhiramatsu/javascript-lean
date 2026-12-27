import Test262ClassBoxedObserve

/-!
The strictness of the invoking Script has no effect on these class
constructors or on the selected checks. A successful profile includes
all observations and the actual helper mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def inputs : Option Datum → List V
  | none => []
  | some d => [.primitive d]

def run (cls : Layout) (b : Brand) (h : World) : Command → Option World
  | .create x v => create b cls h x (inputs v)
  | .test same x e v => do
    let id ← bound h x
    let actual ← observe h id e
    guard (decide (decide (actual = v) = same))
    return h
  | .length x q => do length h (← bound h x) q

def Step (cls : Layout) (b : Brand) (h t : World) : Command → Prop
  | .create x v => Created b cls h x (inputs v) t
  | .test same x e v => ∃ id actual, ObjectBox.lookup h x = some (.object id) ∧
      Seen h id actual e ∧ decide (actual = v) = same ∧ t = h
  | .length x q => ∃ id, ObjectBox.lookup h x = some (.object id) ∧ Measured h id q t

def execute (cls : Layout) (b : Brand) (h : World) : List Command → Option World
  | [] => some h
  | x::xs => do execute cls b (← run cls b h x) xs

inductive Steps (cls : Layout) (b : Brand) : World → List Command → World → Prop where
  | nil : Steps cls b h [] h
  | next : Step cls b h t x → Steps cls b t xs w → Steps cls b h (x::xs) w

def Program.run (p : Program) : Option World := do
  let (cls,h) ← prepare p.brand p.name realm
  execute cls p.brand h p.commands

def Program.accept (helpers : Bool) (p : Program) := decide (p.helper = helpers) && p.run.isSome
def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) :=
  p.helper = helpers ∧
    ∃ cls h t, Prepared p.brand p.name realm cls h ∧ Steps cls p.brand h p.commands t

variable {cls : Layout} {b : Brand} {h t : World} {x : Command} {xs : List Command}
  {helpers : Bool} {p : Program}

theorem step_iff : run cls b h x = some t ↔ Step cls b h t x := by
  cases x with
  | create _ _ => exact create_iff
  | length _ _ =>
    constructor
    · intro ok
      obtain ⟨_,x,ok⟩ := unpack ok
      exact ⟨_,bound_iff.mp x,length_iff.mp ok⟩
    · rintro ⟨_,x,ok⟩
      exact repack (bound_iff.mpr x) (length_iff.mpr ok)
  | test _ _ _ _ =>
    constructor
    · intro ok
      obtain ⟨_,x,ok⟩ := unpack ok
      obtain ⟨_,seen,ok⟩ := unpack ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      exact ⟨_,_,bound_iff.mp x,observe_iff.mp seen,of_decide_eq_true (guarded same),rfl⟩
    · rintro ⟨_,_,x,seen,same,rfl⟩
      exact repack (bound_iff.mpr x) (repack (observe_iff.mpr seen)
        (repack (x := ()) (by rw [decide_eq_true same];rfl) rfl))

theorem steps_iff : execute cls b h xs = some t ↔ Steps cls b h xs t := by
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
    ∃ cls h, Prepared p.brand p.name realm cls h ∧ Steps cls p.brand h p.commands t := by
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
end JsProof.Test262.ClassBoxed
