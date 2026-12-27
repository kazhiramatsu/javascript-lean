import Test262KeyedEffectsObserve

/-!
A Script consists of one mutation run or several fresh exercises. Each
observer resets its log. Every counting probe directly checks the reset
after the pair of assertions. No observable state crosses these boundaries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def execute (arg : Protocol) : List Exercise → Option Unit
  | [] => some ()
  | x::xs => do exercise arg x;execute arg xs

inductive Complete (arg : Protocol) : List Exercise → Prop
  | nil : Complete arg []
  | more : Observed arg x → Complete arg xs → Complete arg (x::xs)

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && (execute p.arg p.body).isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) := p.helper = helpers ∧ Complete p.arg p.body

variable {p : Program} {arg : Protocol} {xs : List Exercise} {helpers : Bool}

theorem complete_sound (ok : execute arg xs = some ()) : Complete arg xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih =>
    obtain ⟨_,first,rest⟩ := unpack ok
    exact .more (exercise_sound first) (ih rest)

theorem accept_sound (ok : p.accept helpers = true) : Passed helpers p := by
  obtain ⟨helper,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true helper,?_⟩
  cases hit : execute p.arg p.body with
  | none => rw [hit] at ok;cases ok
  | some u => cases u;exact complete_sound hit

theorem separate (ok : p.both = true) : p.helpers = false := by
  have eq := (accept_sound ok).1
  unfold Program.helpers Program.accept
  rw [eq];rfl

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_sound checked⟩
end JsProof.Test262.KeyedEffects
