import FlowClassStringFallbackEnd

/-! The final heap is the one reached by the method calls. The
    witness of the fallback order and the value conversion refer to
    the same invocation. No rollback or second conversion is needed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseFallback.FallbackFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter proto lookup)
open StringScripts.StringFlow (Code OutcomeCode V get get_effect)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff)
open StringSplitOrder (Methods Body ops find invoke)
open StringSplitOrder.OrderFlow (body body_effect source source_iff)
open StringFallbackOrder (Fallback)
open Strings.Entrance (Failure)
variable {i : ObjectId} {ms : Methods} {h t : World}
open Objects.Strings
variable {p : Program} {mode : Bool} {s : Text}

def receiver (name : String) : Code ObjectId :=
  .read fun h =>
    match h.extra.read name with
    | some (.object i) => .done i
    | _ => .blocked "unavailable receiver"

theorem receiver_iff {name} :
    Runs machine (receiver name) h i t ↔ h.extra.read name = some (.object i) ∧ t = h := by
  rw [receiver,Runs.read_iff]
  constructor
  · intro got
    cases eq : h.extra.read name with
    | none => rw [eq] at got; cases got
    | some v =>
      rw [eq] at got
      cases v <;> cases got
      exact ⟨rfl,rfl⟩
  rintro ⟨got,rfl⟩
  rw [got]
  exact .done

def invocation (mode : Bool) (p : Program) (ms : Methods) : Code (Except Failure Text) :=
  (receiver p.name).bind fun i =>
  (resolve (target mode p.direction) (.object i)).bind fun _ =>
  (convert ms i).bind (after ms mode p.direction)

def Enter (mode : Bool) (p : Program) (h : World) (i : ObjectId) (u : World) :=
  h.extra.read p.name = some (.object i) ∧
    StringMethodLoan.Resolved (target mode p.direction) h (.object i) u

theorem invocation_iff {res} :
    Runs machine (invocation mode p ms) h res t ↔
    ∃ i u out, Enter mode p h i u ∧ Fallback ms u i out ∧ out.2 = t ∧
      LocaleCase.run (domain mode) p.direction (ops ms) u (.object i) = some (res,t) := by
  rw [invocation,Runs.bind_iff]
  constructor
  · rintro ⟨i,_,read,rest⟩
    obtain ⟨got,rfl⟩ := receiver_iff.mp read
    obtain ⟨_,u,method,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨r,z,cast,finish⟩ := Runs.bind_iff.mp more
    obtain rfl := after_state finish
    have path := convert_iff.mp cast
    exact ⟨i,u,_,⟨got,resolve_iff.mp method⟩,path,rfl,
      (after_effect path ..).symm.trans (Flow.Linear.runs_iff.mp finish)⟩
  rintro ⟨i,u,⟨r,z⟩,⟨got,method⟩,path,eq,done⟩
  change z = t at eq
  subst z
  exact ⟨_,_,receiver_iff.mpr ⟨got,rfl⟩,.bind (resolve_iff.mpr method)
    (.bind (convert_iff.mpr path) (Flow.Linear.runs_iff.mpr ((after_effect path ..).trans done)))⟩

def plain (p : StringLocaleFallback.Program) : Program :=
  ⟨p.name,p.fields,p.direction,p.goal⟩

theorem returned_iff : Runs machine (invocation false p ms) h (.ok s) t ↔ Returned p ms h s t := by
  rw [invocation_iff]
  constructor
  · rintro ⟨i,u,out,entered,path,eq,done⟩
    exact ⟨i,u,out,entered,path,eq,Casing.normal_iff.mp done⟩
  rintro ⟨i,u,out,entered,path,eq,done⟩
  exact ⟨i,u,out,entered,path,eq,Casing.normal_iff.mpr done⟩

theorem localized_iff {q} : Runs machine (invocation true (plain q) ms) h (.ok s) t ↔
    StringLocaleFallback.Returned q ms h s t := by
  rw [invocation_iff]
  constructor
  · rintro ⟨i,u,out,entered,path,eq,done⟩
    have normal := LocaleCase.normal_iff.mp done
    exact ⟨i,u,out,entered,path,eq,normal,fun _ ok => normal.runs ok.agrees⟩
  rintro ⟨i,u,out,entered,path,eq,done,_⟩
  exact ⟨i,u,out,entered,path,eq,LocaleCase.normal_iff.mpr done⟩

end JsProof.Test262.StringCaseFallback.FallbackFlow
