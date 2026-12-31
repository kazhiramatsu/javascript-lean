import Test262SmTypedSpeciesRun
import Test262SmTypedShellTrace

/-!
Every native constructor executes the default and abrupt cases and visits the full inner roster. Selection is evaluated independently for assignment and for a literal holder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff)

structure Row (p : Program) (c : Ctor) : Prop where
  fallback : Sliced c.element c.element .absent p.fallback
  invalid : Raises c.element false p.invalid
  math : Sliced c.element c.element .math p.math
  empty : Sliced c.element c.element .empty p.empty
  nullish : Sliced c.element c.element .nullish p.nullish
  inner : Each .native fun k =>
    Sliced c.element k.element (named false c.element k.element) p.direct ∧
    Sliced c.element k.element (named true c.element k.element) p.wrapped
  wrong : Raises c.element true p.wrong

def approved (p : Program) :=
  p.fallback.approved && (p.invalid.approved && (p.math.approved &&
    (p.empty.approved && (p.nullish.approved && (p.direct.approved &&
      (p.wrapped.approved && p.wrong.approved))))))

def Runs (p : Program) :=
  approved p = true ∧ SmTypedShell.Complete .native (Row p) 2

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  refine ⟨fun h => ⟨h,SmTypedShell.complete_iff.mpr ?_⟩,fun h => h.1⟩
  intro c seen
  have no := (numeric seen).2
  unfold approved at h
  repeat rw [Bool.and_eq_true] at h
  obtain ⟨a,b,d,e,f,g,j,k⟩ := h
  have refl : false = true ↔ c.element ≠ c.element :=
    ⟨fun impossible => (by cases impossible),fun ne => False.elim (ne rfl)⟩
  refine ⟨success no no rfl refl a,raises _ _ b,success no no rfl refl d,
    success no no rfl refl e,success no no rfl refl f,each_iff.mpr ?_,raises _ _ k⟩
  intro t mem
  exact ⟨chosen _ no (numeric mem).2 g,chosen _ no (numeric mem).2 j⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedSpecies
