import Test262KeyedInsertRead

/-!
Whole Script evidence for 2026 receiver checks, method descriptors
and constructor tests. The helper class must match exactly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base State)
open ObjectBox (World)

open KeyedShape (Helper)

def sequence (s : State) : List Command → Option State
  | [] => some s
  | c::cs => do sequence (← run s c) cs

inductive Steps : State → List Command → State → Prop
  | done : Steps s [] s
  | more : Step s t c → Steps t cs z → Steps s (c::cs) z

theorem sequence_sound {s cs z} (ok : sequence s cs = some z) : Steps s cs z := by
  induction cs generalizing s with
  | nil => cases ok; exact .done
  | cons _ _ ih =>
    obtain ⟨_,first,tail⟩ := unpack ok
    exact .more (step_sound first) (ih tail)

def execute : Program → Option Unit
  | .metadata a c => metadata a c
  | .constructor a e args => newMethod a e args
  | .gates cs => do
    let _ ← sequence initial cs
    return ()

def Success : Program → Prop
  | .metadata a c => Metadata a c
  | .constructor a e args => NewMethod a e args
  | .gates cs => ∃ z, Steps initial cs z

def Program.accept (use : Helper) (p : Program) := decide (p.helper = use) && (execute p).isSome
def Program.both := Program.accept .bare
def Program.helpers := Program.accept .property
def Program.constructors := Program.accept .construct

def Passed (use : Helper) (p : Program) := p.helper = use ∧ Success p

variable {p : Program} {use other : Helper}


theorem execute_sound (ok : execute p = some ()) : Success p := by
  cases p with
  | metadata => exact metadata_sound ok
  | constructor => exact construct_sound ok
  | gates =>
    obtain ⟨_,ran,_⟩ := unpack ok
    exact ⟨_,sequence_sound ran⟩

theorem accept_sound (ok : p.accept use = true) : Passed use p := by
  obtain ⟨mode,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true mode,execute_sound ?_⟩
  cases hit : execute p with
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
end JsProof.Test262.KeyedInsert
