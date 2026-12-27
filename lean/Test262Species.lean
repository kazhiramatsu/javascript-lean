import Test262SpeciesCalls

/-! The exact source is tied to the selected host profile, every
statement and its final heap. The trace relates each caught exception to
the same method outcome used to resume the remaining statements. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

def Observed (h : Realm) (obs : Observation) : Prop :=
  match obs with
  | .builtin m => Installed m
  | _ => obs.check h = some true

theorem observed_iff {h : Realm} {obs : Observation} :
    obs.check h = some true ↔ Observed h obs := by
  cases obs with
  | builtin m => exact ⟨fun _ => installed m,fun _ => rfl⟩
  | _ => exact Iff.rfl

def Performs (h : Realm) (s : Statement) (t : Realm) : Prop :=
  match s with
  | .invoke fresh name c =>
    ∃ x u, Called h c (.normal x,u) ∧ bind fresh u name x = some t
  | .throws kind c => ∃ out, Called h c (out,t) ∧ matchesError t kind out = true
  | .assertValue obs => Observed h obs ∧ h = t
  | _ => step h s = some t

variable {h t u : Realm}

theorem step_iff {s : Statement} : step h s = some t ↔ Performs h s t := by
  cases s with
  | invoke fresh name c =>
    constructor
    · intro ok
      obtain ⟨⟨result,next⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal x => exact ⟨x,next,call_iff.mp done,rest⟩
      | _ => cases rest
    · rintro ⟨_,_,done,rest⟩
      exact Assign.bind_some_iff.mpr ⟨_,call_iff.mpr done,rest⟩
  | throws kind c =>
    constructor
    · intro ok
      obtain ⟨⟨result,next⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only at rest
      cases good : matchesError next kind result with
      | false => rw [good] at rest; cases rest
      | true => rw [good] at rest; cases rest; exact ⟨_,call_iff.mp done,good⟩
    · rintro ⟨result,done,good⟩
      rw [step,call_iff.mpr done]
      dsimp only [Bind.bind,Option.bind]
      rw [good]
      rfl
  | assertValue obs =>
    constructor
    · intro ok
      obtain ⟨b,seen,rest⟩ := Assign.bind_some_iff.mp ok
      cases b <;> cases rest
      exact ⟨observed_iff.mp seen,rfl⟩
    · rintro ⟨seen,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,observed_iff.mpr seen,rfl⟩
  | _ => exact Iff.rfl

inductive Sequence : Realm → List Statement → Realm → Prop where
  | empty {a : Realm} : Sequence a [] a
  | more {a b c : Realm} : Performs a s b → Sequence b ss c → Sequence a (s :: ss) c

theorem execute_iff {ss : List Statement} :
    execute h ss = some t ↔ Sequence h ss t := by
  induction ss generalizing h with
  | nil => exact ⟨fun eq => by cases eq;exact .empty,fun ok => by cases ok;rfl⟩
  | cons s ss ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ran
      cases ran with
      | more first rest => exact ⟨_,step_iff.mpr first,ih.mpr rest⟩

theorem Sequence.unique {ss : List Statement} (one : Sequence h ss t) (two : Sequence h ss u) : t = u :=
  Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two))

def Completes (cross : Bool) (ss : List Statement) : Prop :=
  admitted cross ss = true ∧ ∃ t, Sequence initial ss t

theorem check_iff {cross : Bool} {ss : List Statement} : check cross ss = true ↔ Completes cross ss := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨closed,ran⟩
    cases done : execute initial ss with
    | none => rw [done] at ran; cases ran
    | some t => exact ⟨closed,t,execute_iff.mp done⟩
  · rintro ⟨closed,t,done⟩
    rw [execute_iff.mpr done]
    exact ⟨closed,rfl⟩

def Pass (cross strict : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse cross ts = some ss ∧ Completes cross ss

theorem pass_cut {cross : Bool} {src header body a b : String} {ts : Lex.Tokens} {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse cross ts = some ss)
    (ok : check cross ss = true) (strict : Bool) : Pass cross strict (script strict src) :=
  ⟨a,b,ts,ss,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.SpeciesScripts
