import Test262TryScopeBind

/-!
Assertions run after catch scope is left. A call therefore starts from the global probe binding and then resolves through the closure's saved chain in the current store. SameValue is interpreted by the shared Test262 harness contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open ParameterScope (Store Closure globals parameters variables Resolves)
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)

inductive Origin where
  | outer
  | call (probe : String)
  deriving Lean.ToExpr

def Origin.read (s : Store) : Origin → Option Datum
  | .outer => do
    let .value x ← s.read "x" globals | none
    pure x
  | .call name => do
    let .function f ← s.read name globals | none
    f.invoke s

inductive Origin.Read (s : Store) : Origin → Datum → Prop
  | outer : s.slot .global "x" = some (some (.value x)) → Read s .outer x
  | call : s.slot .global name = some (some (.function f)) →
      Resolves s f.name f.outer r → s.slot r f.name = some (some (.value x)) →
      Read s (.call name) x

theorem global_iff {s : Store} {name cell} :
    s.read name globals = some cell ↔ s.slot .global name = some (some cell) := by
  rw [ParameterScope.read_iff]
  constructor
  · rintro ⟨_,found,eq⟩
    cases found with
    | here => exact eq
    | parent _ impossible => cases impossible
  · intro eq
    exact ⟨_,.here eq,eq⟩

theorem read_iff {s key x} : Origin.read s key = some x ↔ Origin.Read s key x := by
  constructor
  · intro ok
    cases key with
    | outer =>
      obtain ⟨v,read,tail⟩ := unpack ok
      cases v with
      | value => cases tail;exact .outer (global_iff.mp read)
      | function => cases tail
    | call name =>
      obtain ⟨v,read,tail⟩ := unpack ok
      cases v with
      | value => cases tail
      | function f =>
        obtain ⟨_,resolve,hit⟩ := ParameterScope.invoked_iff.mp tail
        exact .call (global_iff.mp read) resolve hit
  · intro ok
    cases ok with
    | outer hit => exact repack (global_iff.mpr hit) rfl
    | call read resolve hit =>
      exact repack (global_iff.mpr read) (ParameterScope.invoked_iff.mpr ⟨_,resolve,hit⟩)

structure Probe where
  key : Origin
  expected : Datum
  deriving Lean.ToExpr

def Probe.check (s : Store) (p : Probe) :=
  match p.key.read s with
  | some x => Harness.same x p.expected
  | none => false

theorem probe_iff {s p} : Probe.check s p = true ↔ Origin.Read s p.key p.expected := by
  unfold Probe.check
  constructor
  · intro h
    cases hit : p.key.read s with
    | none => rw [hit] at h;cases h
    | some x =>
      rw [hit] at h
      have eq := (Harness.same_iff x p.expected).mp h
      rw [eq] at hit
      exact read_iff.mp hit
  · intro ok
    rw [read_iff.mpr ok]
    exact (Harness.same_iff _ _).mpr rfl

def verify (s : Store) : List Probe → Bool
  | [] => true
  | p :: ps => p.check s && verify s ps

theorem verify_iff {s ps} : verify s ps = true ↔
    ∀ p ∈ ps, Origin.Read s p.key p.expected := by
  induction ps with
  | nil => exact ⟨(fun _ _ mem => by cases mem),fun _ => rfl⟩
  | cons p ps ih =>
    rw [verify,Bool.and_eq_true,probe_iff,ih]
    constructor
    · rintro ⟨head,rest⟩ a mem
      cases mem with
      | head => exact head
      | tail _ hit => exact rest _ hit
    · intro all
      exact ⟨all _ (.head _),fun a mem => all a (.tail _ mem)⟩

end JsProof.Test262.TryScope
