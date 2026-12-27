import Test262KeyedShapeConstruction

/-!
Programs, including helper classification and every observation, are
bound to complete source text in both strict and ordinary Script goals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)
open ObjectBox (World)

def run : Program → Option Unit
  | .metadata s k q => metadata s k q
  | .descriptor s a b w => descriptor s a b w
  | .returnThis s => returnThis s
  | .name s d => named s d
  | .aliasOf b m q => aliasOf b m q
  | .constructor b answer arg => positive b answer arg
  | .standard b answer arg => standard b answer arg
  | .direct b x y => direct b x y

def Success : Program → Prop
  | .metadata s k q => Metadata s k q
  | .descriptor s a b w => Accessor s a b w
  | .returnThis s => Returns s
  | .name s d => Named s d
  | .aliasOf b m q => Aliased b m q
  | .constructor b answer arg => Positive b answer arg
  | .standard b answer arg => Standard b answer arg
  | .direct b x y => Direct b x y

def Program.accept (use : Helper) (p : Program) := decide (p.helper = use) && (run p).isSome
def Program.both := Program.accept .bare
def Program.helpers := Program.accept .property
def Program.constructors := Program.accept .construct

def Passed (use : Helper) (p : Program) := p.helper = use ∧ Success p

variable {p : Program} {use other : Helper}

theorem run_sound (ok : run p = some ()) : Success p := by
  cases p with
  | metadata => exact metadata_sound ok
  | descriptor => exact accessor ok
  | returnThis => exact returns ok
  | name => exact named_sound ok
  | aliasOf => exact aliased ok
  | constructor => exact positive_sound ok
  | standard => exact standard_sound ok
  | direct => exact direct_sound ok

theorem accept_sound (ok : p.accept use = true) : Passed use p := by
  obtain ⟨mode,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true mode,run_sound ?_⟩
  cases hit : run p with
  | none => rw [hit] at ran;cases ran
  | some => rfl

theorem unique_helper (ok : p.accept use = true) (also : p.accept other = true) : use = other :=
  (accept_sound ok).1.symm.trans (accept_sound also).1

def Pass (use : Helper) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed use p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept use = true) (mode : Bool) : Pass use mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_sound checked⟩
end JsProof.Test262.KeyedShape
