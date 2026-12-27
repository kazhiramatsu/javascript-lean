import Test262EnumerateTrapsRead
import Test262EnumerateTrapsRun

/-!
The helper flag is part of each certificate. A normal completion must
produce a fresh result array as well as satisfy the final log assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
def Match (p : Program) (es : Effects) : Prop :=
  match p with
  | .logging _ words _ expected => printed words es = some expected
  | .missing expected => es.mapM Event.methodName = some expected

theorem log_iff {p : Program} {es} : correctLog es p = true ↔ Match p es := by
  cases p <;> rw [correctLog,Match,decide_eq_true_eq]

def Program.Success (p : Program) (helper : Bool) : Prop :=
  p.active = helper ∧ ∃ h r i, beginRun p = some h ∧
    Objects.Enumerate.Enumerates (ops p.active) h p.method (.object outer) r ∧
    r.result = .normal i ∧ Match p r.heap.extra.reverse

theorem run_iff {p : Program} {r} : p.run = some r ↔
    ∃ h, beginRun p = some h ∧
      Objects.Enumerate.Enumerates (ops p.active) h p.method (.object outer) r := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨h,init,run⟩ := unpack ok
    exact ⟨h,init,Objects.Enumerate.run_iff.mp run⟩
  · rintro ⟨h,init,run⟩
    exact repack init (Objects.Enumerate.run_iff.mpr run)

theorem mode {x y : Bool} : (x == y) = true ↔ x = y := by
  cases x <;> cases y <;> decide

theorem check_iff {p : Program} {helper} : p.check helper = true ↔ p.Success helper := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨active,ok⟩
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some r =>
      obtain ⟨h,init,steps⟩ := run_iff.mp hit
      refine ⟨mode.mp active,?_⟩
      cases r with
      | mk outcome t events =>
        rw [hit] at ok
        cases outcome with
        | throwValue _ | typeError => cases ok
        | normal i => exact ⟨h,_,i,init,steps,rfl,log_iff.mp ok⟩
  · rintro ⟨active,h,r,i,init,steps,result,observed⟩
    refine ⟨mode.mpr active,?_⟩
    rw [run_iff.mpr ⟨h,init,steps⟩]
    cases r with
    | mk completion finalState es =>
      cases result
      exact log_iff.mpr observed

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass {src header body : String} {ts : Tokens} {p : Program} {helper}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem Pass.calls {helper strict src} (accepted : Pass helper strict src) :
    ∃ ts p h r i, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      p.active = helper ∧ beginRun p = some h ∧
      Objects.Enumerate.Enumerates (ops p.active) h p.method (.object outer) r ∧
      r.result = .normal i ∧ Objects.Enumerate.ResultArray (ops p.active) r i ∧
      Match p r.heap.extra.reverse := by
  obtain ⟨ts,p,lex,read,flag,h,r,i,init,steps,result,observed⟩ := accepted
  exact ⟨ts,p,h,r,i,lex,read,flag,init,steps,result,steps.array result,observed⟩
end JsProof.Test262.EnumerateTraps
