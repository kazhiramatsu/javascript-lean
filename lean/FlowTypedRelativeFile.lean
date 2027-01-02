import FlowTypedRelativeSite
import FlowTypedTransferDirect
import FlowTypedAnswerBatch

/-! Missing receivers fail on the slot check, before resolving the
index. Ordinary runs retain the constructor and factory visit order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelativeComposition
open TypedRelative
open GeneratorMeta (V str)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements fetch require)
open DataViewFlow (Trace)
variable {a : Snapshot} {e : Element} {f : Factory} {hook : Option TypedRelative.Hook}
  {h t : TypedRelative.Memory} {b : TypedRelative.Batch} {p : TypedRelative.Program}
  {floating : Bool} {q : TypedRelative.Query} {qs rest : List TypedRelative.Query}
open TypedArrayBrands (resolve typeName)
open TypedArrayBrandComposition (applied applied_eq)
open TypedArrayInstances (initial)
open TypedRangeComposition (member member_iff Linked)
open TypedTransferPlans (Direct direct_iff)
open TypedAnswerComposition (each_iff)
variable {store : TypedArrayBrands.Store} {flags : Features} {half : Bool}

def resolveAt : Code Unit TypedArrayBrands.Entry :=
  fetch (resolve .prototype "at") fun fn =>
    require (typeName initial (.object fn.id) = "function") (.done fn)

theorem resolveAt_iff : Trace resolveAt () method () ↔ Available := by
  rw [resolveAt,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨fn,found,ran⟩
    obtain ⟨name,done⟩ := Flow.Linear.require_iff.mp ran
    cases done
    exact ⟨found,name⟩
  · rintro ⟨found,name⟩
    exact ⟨_,found,Flow.Linear.require_iff.mpr ⟨name,.done⟩⟩

def Failure (store : TypedArrayBrands.Store) (receiver : V) :=
  Trace (applied (.object method.id) receiver []) store (.fail .slot) store

theorem failure_iff {receiver : V} :
    Failure store receiver ↔
      TypedArrayBrands.call store (.object method.id) receiver [] = some (.fail .slot) := by
  rw [Failure,Trace,Flow.Linear.trace_iff,applied_eq]
  cases TypedArrayBrands.call store (.object method.id) receiver [] with
  | none => exact ⟨fun impossible => (nomatch impossible),fun impossible => (nomatch impossible)⟩
  | some result =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

def Denied (store : TypedArrayBrands.Store) := Failure store .undef ∧ Failure store (.primitive .null)

theorem denied_iff : Denied store ↔ Rejected store := and_congr failure_iff failure_iff

def Borrow (e : Element) :=
  Linked "at" method ⟨e,0,none⟩ (.live 0) ∧
    Denied ((TypedArrayStates.Layout.mk e 0 none).store (.live 0))

theorem borrow_iff :
    (Trace (member "at" method e) () () () ∧ Borrow e) ↔ Borrowed e := by
  rw [Borrow,← and_assoc,denied_iff]
  exact and_congr (member_iff (l:=⟨e,0,none⟩)) Iff.rfl

def Run (p : TypedRelative.Program) (flags : Features) (half : Bool) :=
  match p with
  | .invalid => Denied initial ∧ Direct (fun _ => member "at" method) (fun _ => Borrow)
      (Family.numeric.elements half) flags.direct
  | .calls b => Direct (fun _ => member "at" method) (Site b)
      (Family.numeric.elements half) flags.factories

theorem run_iff : Run p flags half ↔ Cases p flags half := by
  cases p with
  | invalid =>
    rw [Run,Cases,each_iff]
    exact and_congr denied_iff (direct_iff (fun _ _ => borrow_iff))
  | calls b =>
    rw [Run,Cases,each_iff]
    exact direct_iff (fun _ _ => site_iff)

def Checked (p : TypedRelative.Program) :=
  Trace resolveAt () method () ∧ ∀ flags : Features, (p ≠ .invalid → flags.immutable = false) →
    ∀ half, Run p flags half

theorem checked_iff : Checked p ↔ Passed p :=
  and_congr resolveAt_iff (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => run_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRelative.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRelative.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRelativeComposition
