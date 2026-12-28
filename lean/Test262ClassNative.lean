import Test262ClassNativeStore

/-!
Class bodies always run in strict mode. The only outer statements
accepted use bound variables and produce the same observations in
both modes. The typed-helper profile is separate from bare Scripts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

def run : Program → Option Unit
  | .slice p => slice p
  | .view p => view p
  | .promise p => promise p
  | .stores p => stores p
  | .typed base c => Typed.check base c

def Satisfied : Program → Prop
  | .slice p => Sliced p
  | .view p => Viewed p
  | .promise p => Promised p
  | .stores p => Stored p
  | .typed base c => ∀ e, Typed.One base e c

def Program.accept (helpers : Bool) (p : Program) := decide (p.helper = helpers) && (run p).isSome
def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) := p.helper = helpers ∧ Satisfied p

variable {p : Program} {helpers : Bool}

theorem satisfied (ok : run p = some ()) : Satisfied p := by
  cases p with
  | slice => exact sliced ok
  | view => exact viewed ok
  | promise => exact promised ok
  | stores => exact stored ok
  | typed => exact Typed.every ok

theorem accept_sound (ok : p.accept helpers = true) : Passed helpers p := by
  obtain ⟨mode,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true mode,satisfied ?_⟩
  cases result : run p with
  | none => rw [result] at ran;cases ran
  | some u => cases u;exact rfl

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_sound checked⟩
end JsProof.Test262.ClassNative
