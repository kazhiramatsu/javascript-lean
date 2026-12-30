import Test262SmTargetCallRepeat

/-!
The two source profiles have distinct permissions. The same parse, call/construct and loop semantics applies to either caller mode. The trace determines the final heap size and identity of a final construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

def approved (dynamic : Bool) (p : Program) :=
  decide (p.mode.dynamic = dynamic) && ((build p.name p.mode).isSome && batch p.rows)

def Runs (dynamic : Bool) (p : Program) :=
  p.mode.dynamic = dynamic ∧ ∃ h, Built p.name p.mode h ∧
    ∀ strict, ∃ u, Batch strict p.mode p.rows h u

theorem approved_iff {dynamic p} : approved dynamic p = true ↔ Runs dynamic p := by
  rw [approved,Bool.and_eq_true_iff,decide_eq_true_iff,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨mode,made,rows⟩
    cases out : build p.name p.mode with
    | none => rw [out] at made;cases made
    | some h =>
      have boot := build_iff.mp out
      exact ⟨mode,h,boot,fun _ => (batch_iff boot.active).mp rows⟩
  · rintro ⟨mode,h,boot,all⟩
    exact ⟨mode,by rw [build_iff.mpr boot];rfl,(batch_iff boot.active).mpr (all false)⟩

def allocations : List Row → Nat
  | [] => 0
  | r::rs => r.iterations * (if r.construct then 1 else 0) + allocations rs

theorem Batch.count {strict m rs h t} (done : Batch strict m rs h t) :
    t.nodes.length = h.nodes.length + allocations rs := by
  induction done with
  | empty => rfl
  | more trace _ _ ih => rw [ih,trace.count,Nat.add_assoc,allocations]

theorem Batch.last {strict m rs h t} (done : Batch strict m rs h t)
    (ends : rs.getLast? = some r) (constructs : r.construct = true) :
    ∃ old : Store, old.node old.nodes.length = none ∧ t.node old.nodes.length = some cell ∧
      result r.construct old = .object old.nodes.length ∧ old.nodes.length + 1 = t.nodes.length := by
  induction done with
  | empty => cases ends
  | @more row h mid tail u trace active rest ih =>
    cases tail with
    | nil =>
      cases rest
      cases ends
      exact trace.finalObject constructs
    | cons => exact ih ends

def Pass (dynamic : Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs dynamic p

theorem verified {dynamic : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) :
    Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass dynamic strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved dynamic p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTargetCall
