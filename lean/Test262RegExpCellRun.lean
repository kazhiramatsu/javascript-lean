import Test262RegExpCellQuery
import Test262RegExpCellLanguage

/-! Carry every successful read, match, lastIndex effect and new
allocation through the remaining script. The binding belongs to
the prefix of assignment commands, not to inline observations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open Objects
open RegExpSetSite (Language)
open RegExpModifier (initial)

variable {α : Type} {m : Language α}

def step (m : Language α) (name : Option String) (r : Frame α) : Command → Option (Frame α)
  | .assign x => assign m r name x
  | .position n => position r name n
  | .inspect x q => do
    let (p,i,t) ← target m r name x
    let h ← inspect m p i t.realm.heap q
    return {t with realm := {t.realm with heap := h}}

inductive Step (m : Language α) (name : Option String) (r : Frame α) : Command → Frame α → Prop
  | assign : Assigned m r name x t → Step m name r (.assign x) t
  | position : Positioned r name n t → Step m name r (.position n) t
  | inspect : Target m r name x p i t → Inspected m p i t.realm.heap q h →
      Step m name r (.inspect x q) {t with realm := {t.realm with heap := h}}

theorem stepped (ok : step m name r c = some t) : Step m name r c t := by
  cases c with
  | assign => exact .assign (assigned ok)
  | position => exact .position (positioned ok)
  | inspect =>
    obtain ⟨⟨p,i,u⟩,ref,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .inspect (targeted ref) (inspected ran)

theorem kept (run : Step m name r (.inspect x q) t) : t.current = r.current := by
  cases run with
  | inspect read _ => exact read.kept

def execute (m : Language α) (name : Option String) :
    Frame α → List Command → Option (Frame α)
  | r,[] => some r
  | r,c :: cs => do execute m name (← step m name r c) cs

inductive Ran (m : Language α) (name : Option String) : Frame α → List Command → Frame α → Prop
  | done : Ran m name r [] r
  | more : Step m name r c t → Ran m name t cs u → Ran m name r (c :: cs) u

theorem executed (ok : execute m name r cs = some t) : Ran m name r cs t := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    obtain ⟨_,one,next⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped one) (ih next)

def dispatch (m : Language α) (p : Program) : Option (Frame α) := do
  let r ← start α initial p.name
  execute m p.name r p.body

def Complete (m : Language α) (p : Program) :=
  ∃ r t, Started α initial p.name r ∧ Ran m p.name r p.body t

theorem complete (ok : (dispatch m p).isSome = true) : Complete m p := by
  cases done : dispatch m p with
  | none => rw [done] at ok;cases ok
  | some t =>
    obtain ⟨r,begin,ran⟩ := Assign.bind_some_iff.mp done
    exact ⟨r,t,started begin,executed ran⟩

def check (p : Program) := (dispatch language p).isSome
def Verified := Complete language

theorem verified (ok : check p = true) : Verified p := complete ok

end JsProof.Test262.RegExpCell
