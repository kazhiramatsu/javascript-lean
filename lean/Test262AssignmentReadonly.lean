import Test262AssignmentReadonlyRules

/-!
Both Script modes share the same non-writable assignment theorem.
The parser fixes the allowed mode and the post-write comparisons.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentReadonly
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

def Seen.agrees (strict : Bool) (f : Frame) : Seen → Bool
  | .caught => strict
  | .unchanged => !strict && ObjectBox.strict f.value f.value
  | .inherited own expected =>
    decide (f.owner ≠ f.receiver) && decide (expected = f.value) &&
      match own with
      | none => strict
      | some b => !strict && decide (b = flag false)

def Program.check (strict : Bool) (p : Program) : Bool :=
  decide (p.strict = strict) &&
    p.site.frame.any (fun f => f.locked && p.observed.agrees strict f)

def Passed (strict : Bool) (p : Program) : Prop :=
  p.strict = strict ∧ ∃ f, p.site.frame = some f ∧ f.Locked ∧
    Set call f.start f.receiver f.property p.rhs (.object f.receiver) f.start.nodes.length
      (.normal false,f.start) ∧
    Objects.Assignment.Executes (f.actions strict p.rhs) f.start (result strict p.rhs,f.start) ∧
    Get call f.start f.receiver f.property (.object f.receiver) f.start.nodes.length
      (.normal f.value,f.start) ∧ p.observed.agrees strict f = true

variable {strict : Bool} {p : Program}

theorem check_iff : p.check strict = true ↔ Passed strict p := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨mode,seen⟩
    cases hit : p.site.frame with
    | none => rw [hit] at seen;cases seen
    | some f =>
      rw [hit] at seen
      change (f.locked && p.observed.agrees strict f) = true at seen
      rw [Bool.and_eq_true] at seen
      have locked := locked_iff.mp seen.1
      exact ⟨of_decide_eq_true mode,f,hit,locked,locked.failed _,locked.unchanged _ _,locked.get,seen.2⟩
  · rintro ⟨mode,f,hit,locked,_,_,_,seen⟩
    refine ⟨decide_eq_true mode,?_⟩
    rw [hit]
    change (f.locked && p.observed.agrees strict f) = true
    rw [locked_iff.mpr locked,seen];rfl

theorem Passed.after_inherited {own : Option V} {expected : V} (ok : Passed strict p)
    (observed : p.observed = .inherited own expected) :
    ∃ f obj, p.site.frame = some f ∧ f.owner ≠ f.receiver ∧
      f.start.node f.receiver = some obj ∧ obj.own f.property = none ∧
      Objects.Assignment.Executes (f.actions strict p.rhs) f.start (result strict p.rhs,f.start) ∧
      Get call f.start f.receiver f.property (.object f.receiver) f.start.nodes.length
        (.normal expected,f.start) := by
  obtain ⟨_,f,frame,locked,_,ran,seen,compare⟩ := ok
  rw [observed,Seen.agrees.eq_def,Bool.and_eq_true,Bool.and_eq_true] at compare
  have other := of_decide_eq_true compare.1.1
  obtain ⟨obj,node,empty⟩ := locked.inherited other
  rw [of_decide_eq_true compare.1.2]
  exact ⟨f,obj,frame,other,node,empty,ran,seen⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

theorem exclusive_mode (checked : p.check strict = true) : p.check (!strict) = false := by
  have actual := (check_iff.mp checked).1
  rw [Program.check,actual]
  cases strict <;> rfl

end JsProof.Test262.AssignmentReadonly
