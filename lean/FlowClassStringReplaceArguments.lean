import FlowClassStringReplaceOutput

/-! Reading bindings precedes conversion, including when a binding is
    overwritten by the call's result. The environment projection also
    lets a borrowed method share the same plan on a heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplace.ReplaceFlow
open Objects
open Objects.Strings.Replacement
open Values (Text Datum)
open Flow.Linear (Code effect sequence machine fetch insist Confirms expectTrue)
open Flow.Linear.Query (Reads)
open Flow.TextReplacement (findAll indices fill filled)
variable {W : Type}

def lookupAtom (env : W → Env) (a : Atom) : Code W Datum :=
  .read fun h => fetch (a.eval (env h)) .done

theorem atom_effect (env : W → Env) (a h) :
    Reads h (lookupAtom env a) (a.eval (env h)) := Reads.take _

def application (limited : Bool) (env : W → Env) (a : Application) : Code W Text :=
  (lookupAtom env a.receiver).bind fun
  | .text s =>
    (lookupAtom env a.search).bind fun search =>
    (lookupAtom env a.replacement).bind fun replacement =>
      if Strings.allowed s then
        fetch (convert search) fun q =>
        fetch (convert replacement) fun t =>
          emit limited a.mode s q t
      else .blocked "oversized receiver"
  | _ => .blocked "primitive string expected"

def evaluated (limited : Bool) (env : Env) (a : Application) : Option Text := do
  let .text s ← a.receiver.eval env | none
  let search ← a.search.eval env
  let replacement ← a.replacement.eval env
  if Strings.allowed s then
    let q ← convert search
    let t ← convert replacement
    emitted limited a.mode s q t
  else none

theorem application_effect (limited) (env : W → Env) (a h) :
    Reads h (application limited env a) (evaluated limited (env h) a) := by
  rw [application,evaluated]
  apply (atom_effect ..).bind
  intro d
  cases d with
  | text s =>
    apply (atom_effect ..).bind
    intro x
    apply (atom_effect ..).bind
    intro y
    cases Strings.allowed s with
    | false => rfl
    | true =>
      apply Reads.fetch
      intro q
      apply Reads.fetch
      intro t
      exact emit_effect ..
  | _ => rfl

theorem bounded {env : W → Env} {a h w t} :
    Flow.Runs machine (application true env a) h w t ↔
      a.run (env h) = some w ∧ t = h := by
  rw [← Flow.VM.execution_iff]
  exact (application_effect ..).trace

theorem evaluated_iff {env a w} : evaluated false env a = some w ↔ Applied env a w := by
  constructor
  · intro yes
    obtain ⟨d,recv,rest⟩ := Assign.bind_some_iff.mp yes
    cases d with
    | text s =>
      obtain ⟨x,getX,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨y,getY,rest⟩ := Assign.bind_some_iff.mp rest
      cases ok : Strings.allowed s with
      | false => rw [ok] at rest; cases rest
      | true =>
        rw [ok] at rest
        obtain ⟨q,query,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨t,tpl,rest⟩ := Assign.bind_some_iff.mp rest
        exact ⟨s,x,y,q,t,listed _,recv,Strings.allowed_iff.mp ok,getX,getY,
          (converted query).1,(converted tpl).1,(converted query).2,(converted tpl).2,
          emitted_iff.mp rest⟩
    | _ => cases rest
  rintro ⟨s,x,y,q,t,_,recv,safe,getX,getY,query,tpl,_,_,out⟩
  rw [evaluated,recv]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [getX,getY]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  have readX : convert x = some q := by rw [convert,query]; rfl
  have readY : convert y = some t := by rw [convert,tpl]; rfl
  rw [ite_eq_left (Strings.allowed_iff.mpr safe),readX,readY]
  exact emitted_iff.mpr out

theorem invocation {env : W → Env} {a h w t} :
    Flow.Runs machine (application false env a) h w t ↔
      Applied (env h) a w ∧ t = h := by
  rw [← Flow.VM.execution_iff,(application_effect ..).trace,evaluated_iff]

end JsProof.Test262.StringReplace.ReplaceFlow
