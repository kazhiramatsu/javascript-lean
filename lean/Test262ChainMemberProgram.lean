import Test262ChainMemberTail

/-!
One ordered Script execution. The first twenty-one comparisons include exactly two calls through the tagged-template registry. The class tail continues with the same heap nodes. It accounts for the remaining six comparisons and cannot run when any earlier assertion fails.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)
open ChainCall (Memory Store)

structure Program where
  field : Nat
  functionValue : Nat
  commands : List Command
  ending : Heritage.Expected
  deriving Lean.ToExpr

def count : List Command → Nat
  | [] => 0
  | .letValue .. :: rest => count rest
  | .compare .. :: rest => count rest + 1

def Program.start (p : Program) := Receiver.setup p.field p.functionValue

def Tagged (h : Store) :=
  h.extra.calls.map ChainCall.Event.summary = [(.undef,1),(.undef,1)]

instance (h : Store) : Decidable (Tagged h) := by unfold Tagged; infer_instance

def prefixRun (p : Program) : Option Store := do
  guard (count p.commands = 21)
  let h ← series p.start p.commands
  guard (Tagged h)
  pure h

def execute (p : Program) : Option ObjectBox.World := do
  let h ← prefixRun p
  let u ← Heritage.hierarchy (ChainCall.project h) p.ending
  Heritage.final u p.ending

def check (p : Program) := (execute p).isSome

def Effects (p : Program) :=
  count p.commands = 21 ∧ ∃ h u w, Series p.start p.commands h ∧ Tagged h ∧
    Heritage.Inspected (ChainCall.project h) p.ending u ∧ Heritage.Final u p.ending w

theorem prefix_iff {p h} :
    prefixRun p = some h ↔ count p.commands = 21 ∧ Series p.start p.commands h ∧ Tagged h := by
  constructor
  · intro ok
    obtain ⟨_,n,ok⟩ := unpack ok
    obtain ⟨_,series,ok⟩ := unpack ok
    obtain ⟨_,tags,done⟩ := unpack ok
    cases done
    exact ⟨allowed n,series_iff.mp series,allowed tags⟩
  · rintro ⟨n,history,tags⟩
    exact repack (permit n) (repack (series_iff.mpr history) (repack (permit tags) rfl))

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    unfold check at ok
    cases done : execute p with
    | none => rw [done] at ok; cases ok
    | some final =>
      obtain ⟨h,pre,done⟩ := unpack done
      obtain ⟨u,methods,last⟩ := unpack done
      obtain ⟨n,series,tags⟩ := prefix_iff.mp pre
      exact ⟨n,h,u,final,series,tags,Heritage.hierarchy_iff.mp methods,Heritage.final_iff.mp last⟩
  · rintro ⟨n,h,u,w,series,tags,methods,last⟩
    have ran : execute p = some w := repack (prefix_iff.mpr ⟨n,series,tags⟩)
      (repack (Heritage.hierarchy_iff.mpr methods) (Heritage.final_iff.mpr last))
    rw [check,ran]
    rfl

end JsProof.Test262.ChainMember
