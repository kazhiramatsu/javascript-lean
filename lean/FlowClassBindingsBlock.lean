import FlowClassBindingsRead

/-! Static blocks share the enclosing state. Their abrupt completion skips
    the remainder of both the block and the enclosing element list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : State} {d : Definition} {l : Option Local} {b : Boundary}

def normal : Task Boundary := .read fun s => .done (.normal s)
def thrown : Task Boundary := .read fun s => .done (.thrown s)

def proceed (tail : Task Boundary) : Boundary → Task Boundary
  | .normal _ => tail
  | .thrown u => .done (.thrown u)

def chain {α : Type} (step : α → Task Boundary) : List α → Task Boundary
  | [] => normal
  | x::xs => (step x).bind (proceed (chain step xs))

def write (l : Option Local) (name : String) (v : V) : Task Unit :=
  .read fun s =>
    if !matchesLocal l name && !s.captured .inside name then assign name v
    else .blocked "write to a protected binding"

theorem write_iff {name v} :
    Runs machine (write l name v) s () t ↔ ClassBindings.write s l name v = some t := by
  rw [write,Runs.read_iff,ClassBindings.write]
  dsimp only [guard]
  split
  · exact assign_iff
  · exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

def command (d : Definition) (l : Option Local) : Command → Task Boundary
  | .assign x e =>
    (expression d l e).bind fun v => (write l x v).bind fun _ => normal
  | .raise x => (blockRead l x).bind fun
    | .errorObject => thrown
    | _ => .blocked "expected the captured exception"

theorem assignment {x e} :
    Runs machine (command d l (.assign x e)) s b t ↔
      ∃ v, Expr.eval d s l e = some v ∧ ClassBindings.write s l x v = some t ∧
        b = .normal t := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,one,rest⟩
    obtain ⟨ok,rfl⟩ := (expression_iff _ _ _).mp one
    obtain ⟨⟨⟩,_,put,last⟩ := Runs.bind_iff.mp rest
    rw [normal,Runs.read_iff] at last
    cases last
    exact ⟨_,ok,write_iff.mp put,rfl⟩
  · rintro ⟨_,ok,put,rfl⟩
    exact ⟨_,_,(expression_iff _ _ _).mpr ⟨ok,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,write_iff.mpr put,.read .done⟩⟩

theorem raise_iff {x} :
    Runs machine (command d l (.raise x)) s b t ↔
      ClassBindings.blockRead s l x = some .errorObject ∧ b = .thrown s ∧ s = t := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,one,last⟩
    obtain ⟨ok,rfl⟩ := (block_read _ _).mp one
    cases v with
    | errorObject =>
      have last := Runs.read_iff.mp last
      cases last
      exact ⟨ok,rfl,rfl⟩
    | _ => cases last
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨_,_,(block_read _ _).mpr ⟨ok,rfl⟩,.read .done⟩

def block (d : Definition) (l : Option Local) := chain (command d l)

theorem block_iff {xs} :
    Runs machine (block d l xs) s b t ↔ Trace d l s xs b ∧ b.state = t := by
  constructor
  · induction xs generalizing s b with
    | nil =>
      intro run
      have only := Runs.read_iff.mp run
      cases only
      exact ⟨.done,rfl⟩
    | cons x xs ih =>
      intro run
      obtain ⟨_,_,one,more⟩ := Runs.bind_iff.mp run
      cases x with
      | assign =>
        obtain ⟨_,got,put,rfl⟩ := assignment.mp one
        obtain ⟨tail,eq⟩ := ih more
        exact ⟨.assign got put tail,eq⟩
      | raise =>
        obtain ⟨got,rfl,rfl⟩ := raise_iff.mp one
        cases more
        exact ⟨.raise got,rfl⟩
  · rintro ⟨run,rfl⟩
    induction run with
    | done => exact .read .done
    | assign got put _ ih =>
      exact Runs.bind_iff.mpr ⟨_,_,assignment.mpr ⟨_,got,put,rfl⟩,ih⟩
    | raise got => exact Runs.bind_iff.mpr ⟨_,_,raise_iff.mpr ⟨got,rfl,rfl⟩,.done⟩

end JsProof.Test262.ClassBindings.BindingFlow
