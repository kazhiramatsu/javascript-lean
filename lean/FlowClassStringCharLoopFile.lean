import FlowClassStringLoopCharWalk

/-! An identical-input fast path and a finite comparison both
    correspond to the full loop with two member calls per step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCharLoop.WindowFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)
open StringCalls (initial)
open StringCalls.LoopFlow (fixed)
variable {x y : Text} {i hi : Int} {t : World} {n : Nat}

variable {p : Program}

def Complete (p : Program) :=
  Valid p ∧ ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (walk p.left p.right p.high p.low p.count) initial)
    (Flow.VM.start (.done ()) t)

theorem program_iff (ok : Valid p) :
    Runs machine (walk p.left p.right p.high p.low p.count) initial () t ↔
    Iterations p.left p.right p.high p.low p.count ∧ t = initial := by
  apply walk_iff ok.1 ok.2.1 ok.2.2.2.1 ok.2.2.2.2.1
  rw [Program.count,Int.toNat_of_nonneg (Int.sub_nonneg.mpr (Int.le_of_lt ok.2.2.1)),
    Int.add_comm,Int.sub_add_cancel]

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,methods _ _,((program_iff ok).mp (Flow.VM.execution_iff.mp ran)).1⟩
  rintro ⟨ok,_,iter⟩
  exact ⟨ok,_,Flow.VM.execution_iff.mpr ((program_iff ok).mpr ⟨iter,rfl⟩)⟩

theorem accepted : Complete p ↔ check p = true := complete_iff.trans check_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCharLoop.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCharLoop.WindowFlow
