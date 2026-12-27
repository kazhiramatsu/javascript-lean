import Test262ArgumentEscapeRead
import Test262ArgumentEscapeLoop
import Test262ArgumentEscapeChecks

/-! Whole-Script success without vacuous loops or discarded post-states.
The source reader resolves the local names in both forms. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

def parse := Read.parse

def inMode (strict : Bool) : Program → Bool
  | .loop p => p.run
  | .construct p => (p.run strict).isSome

def Completes (strict : Bool) : Program → Prop
  | .loop p => p.Passes strict
  | .construct p => ∃ t, p.Sequence strict t

def check (p : Program) := inMode false p && inMode true p

theorem inMode_iff (strict : Bool) (p : Program) :
    inMode strict p = true ↔ Completes strict p := by
  cases p with
  | loop p => exact Loop.run_iff
  | construct p =>
    change (p.run strict).isSome = true ↔ ∃ t, p.Sequence strict t
    constructor
    · intro ok
      cases eq : p.run strict with
      | none => rw [eq] at ok; cases ok
      | some t => exact ⟨t,Construction.run_iff.mp eq⟩
    · rintro ⟨t,steps⟩
      rw [Construction.run_iff.mpr steps]; rfl

theorem check_iff {p : Program} :
    check p = true ↔ ∀ strict, Completes strict p := by
  rw [check,Bool.and_eq_true,inMode_iff,inMode_iff]
  exact ⟨fun pair strict => by cases strict; exact pair.1; exact pair.2,
    fun all => ⟨all false,all true⟩⟩

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (FrameScan.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ Completes strictMode ss

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {ss : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : FrameScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨a,b,ts,ss,lexedWith _ bind comment tokens strictMode,parsed,check_iff.mp ok strictMode⟩

end JsProof.Test262.ArgumentEscape
