import FlowTypedInputBigAnswer
import FlowTypedSequenceBatch

/-! A single numeric result parameter suffices for the power expression
2 raised to 63. Both directions quantify over every Number, with no
rounding assumption. Every constructor also receives the same actual
ordered list of argument arrays. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBigComposition
open TypedInputBig
open TypedInputCells (Memory)
open TypedInputHooks (route)
open TypedInput (request)
open TypedSetBigInt (Command Answer)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits bigints)
open Flow.Linear (Code effect sequence fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {p : TypedInputBig.Program} {e : Element} {h t : Memory}
  {out : End TypedInputCells.State} {s : Carrier} {f : Factory} {ans : Answer} {xs : List V}
open TypedSequencePlans (batch_iff)
open Flow.Events (compile)
open Values (Number)
variable {cs : List Command} {fs : List Factory} {pow : Number → Number → Number}

def Commands (f : Factory) (e : Element) (x : Number) (cs : List Command) :=
  Trace (compile (fun c => literal (c.items x)) cs) () (cs.map fun c => data (c.items x)) () ∧
    ∀ c ∈ cs, ∃ out, Derived (c.items x) c.answer e f out

theorem commands_iff :
    Commands f e (pow (.ofNat 2) (.ofNat 63)) cs ↔ TypedInputBig.Commands f e pow cs := by
  rw [Commands,batch_iff]
  induction cs with
  | nil => exact ⟨fun _ => .nil,fun _ => ⟨fun _ no => (nomatch no),fun _ no => nomatch no⟩⟩
  | cons c cs ih =>
    constructor
    · rintro ⟨input,run⟩
      obtain ⟨z,one⟩ := run c (.head _)
      exact .cons (derived_iff.mp one)
        (ih.mp ⟨fun d mem => input d (.tail c mem),fun d mem => run d (.tail c mem)⟩)
    · intro all
      cases all with
      | cons first rest =>
        obtain ⟨input,body⟩ := ih.mpr rest
        constructor
        · intro d mem
          cases mem with
          | head => exact literal_iff.mpr first.literal
          | tail _ pos => exact input d pos
        · intro d mem
          cases mem with
          | head => exact ⟨_,derived_iff.mpr first⟩
          | tail _ pos => exact body d pos

def Table (p : TypedInputBig.Program) (x : Number) (fs : List Factory) :=
  ∀ f ∈ fs, Visits (fun e => Commands f e x p.calls) bigints

theorem table_iff : Table p (pow (.ofNat 2) (.ofNat 63)) fs ↔ Group p pow fs := by
  induction fs with
  | nil => exact ⟨fun _ => .nil,fun _ _ no => nomatch no⟩
  | cons f fs ih =>
    constructor
    · intro all
      exact .cons (TypedArrayFamily.visits_iff.mpr fun e m =>
        commands_iff.mp (TypedArrayFamily.visits_iff.mp (all f (.head _)) e m))
        (ih.mp fun g m => all g (.tail f m))
    · intro ok
      cases ok with
      | cons first rest =>
        intro g mem
        cases mem with
        | head => exact TypedArrayFamily.visits_iff.mpr fun e m =>
            commands_iff.mpr (TypedArrayFamily.visits_iff.mp first e m)
        | tail _ inside => exact ih.mpr rest g inside

def Checked (p : TypedInputBig.Program) :=
  p.calls ≠ [] ∧ ∀ flags : Features, flags.immutable = false → ∀ x, Table p x flags.factories

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ⟨live,all⟩ => ⟨live,fun flags off pow =>
    (table_iff (pow:=pow)).mp (all flags off (pow (.ofNat 2) (.ofNat 63)))⟩,
    fun ⟨live,all⟩ => ⟨live,fun flags off x => table_iff.mpr (all flags off (fun _ _ => x))⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedInputBig.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedInputBig.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInputBigComposition
