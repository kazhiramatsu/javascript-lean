import FlowArrayFromDDAArray
import FlowArrayFromDDARow

/-! A VM failure at the exact iterator acquisition phase and its
branch-specific heap effect are necessary for the throws assertion.
The typed formulation works for every choice of later constructor
operations and for all helper configurations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAFromComposition
open Flow (Runs)
open Flow.Linear (machine Code effect isolate insist fetch)
open Objects (ObjectId)
open Objects.TypedArrays (Element)
open Objects.Iteration
open HTMLDDAGetMethod (World Trace hostId tag getter initial)
open HTMLDDAIterator (ops call iteratorKey after)
open HTMLDDAFrom
open GeneratorMeta (key)
open TypedArrayFamily (Family Factory Features)

open Objects.TypedArrays

def Round (z : Targets) (flags : Features) (half : Bool) (log : Trace) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (roster z half flags.factories) [])
    (Flow.VM.start (.done ()) log)

def Checked (p : HTMLDDAFrom.Program) : Prop :=
  Ready ∧ p.typeError = true ∧ match p.branch with
    | .array => ∀ ctor, ArrayFailure ctor (after emptyResult src)
    | .typed => ∀ (z : Targets) (flags : Features) (half : Bool),
        ∃ log, Round z flags half log ∧
          log.length = (Family.numeric.elements half).length * flags.factories.length

/-- Blocking each downstream effect witnesses that none is required. -/
def blocked : Targets where
  constructor _ _ := assigned.nodes.length
  operations _ _ :=
    {hooks := ops, constructor := fun _ _ => false, construct := fun _ _ _ => none,
     slots := fun _ _ => none, load := fun _ _ => .detached,
     length := fun _ _ => none, put := fun _ _ _ _ => none}

variable {p : HTMLDDAFrom.Program}

theorem checked_iff : Checked p ↔ Verified p := by
  unfold Checked Verified
  rw [and_iff_right ready,and_iff_right HTMLDDAFrom.setup.1,and_iff_right HTMLDDAFrom.setup.2.2]
  apply and_congr Iff.rfl
  cases p.branch with
  | array =>
    exact ⟨fun all => array_failed_iff.mp (all assigned.nodes.length),
      fun known _ => array_failed_iff.mpr known⟩
  | typed =>
    constructor
    · intro all flags half
      obtain ⟨log,ran,size⟩ := all blocked flags half
      rw [Round,Flow.VM.execution_iff,roster_iff] at ran
      exact ⟨_,ran,size⟩
    · intro all z flags half
      obtain ⟨log,ran,size⟩ := all flags half
      exact ⟨log,by rw [Round,Flow.VM.execution_iff,roster_iff]; exact ran,size⟩

theorem allocation_difference {ctor : ObjectId} {rest : Static.Ops Trace} {h t : World}
    (a : ArrayFailure ctor h) (b : Runs machine (typed ctor rest) (withLog []) (.openIt,.typeError) t) :
    h.nodes.length = t.nodes.length + 1 ∧ h.extra = [event] ∧ t.extra = [event] := by
  rw [array_iff.mp a,(typed_iff.mp b).2.2]
  exact ⟨rfl,rfl,rfl⟩

def Pass (b : Branch) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.branch = b ∧ Checked p

theorem pass_iff {b : Branch} {strict : Bool} {effective : String} :
    Pass b strict effective ↔ HTMLDDAFrom.Pass b strict effective :=
  ⟨fun ⟨ts,p,l,r,c,ran⟩ => ⟨ts,p,l,r,c,checked_iff.mp ran⟩,
    fun ⟨ts,p,l,r,c,ran⟩ => ⟨ts,p,l,r,c,checked_iff.mpr ran⟩⟩

theorem pass {b : Branch} {src header body : String} {ts : Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (branch : p.branch = b) (accepted : check p = true) (strict : Bool) :
    Pass b strict (script strict src) :=
  pass_iff.mpr (HTMLDDAFrom.pass joined comment lex parsed branch accepted strict)

end JsProof.Test262.HTMLDDAFromComposition
