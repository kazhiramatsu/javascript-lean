import Test262WithTypedStore

/-!
Execute the strict callback under its captured environment, or the direct sloppy expression. The descriptor query is outside that scope. Only an absent own property returns undefined. The exact postcondition holds for every initial byte store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithTyped
open Objects
open Objects.DataViews (Bytes zeros)
open GeneratorMeta (key num unpack repack)
open WithEval (globalScope)

structure Program where
  strictCallback : Bool
  count : Nat
  old : Nat
  rhs : Nat
  deriving Lean.ToExpr

structure Observation where
  caught : Nat
  statement : Objects.Value
  descriptor : Option Descriptor
  returned : Objects.Value
  deriving DecidableEq

def bindings (h : Storage) := WithEval.fetch (WithEval.context Bytes "env")
  [globalScope] globalScope h

theorem outer (o mem) : bindings (realm o mem) = some (.object 1,realm o mem) := rfl

def expect (p : Program) : Observation :=
  if p.strictCallback then ⟨1,.undef,none,.undef⟩ else ⟨0,num p.rhs,none,.undef⟩

def consume : Bool → Objects.Completion Objects.Value → Option (Nat × Objects.Value)
  | true,.throwValue e => if e = referenceError then some (1,.undef) else none
  | false,.normal v => some (0,v)
  | _,_ => none

def run (p : Program) (mem : Bytes) : Option (Observation × Storage) := do
  let h ← start (num p.old) mem
  let (.object 1,t) ← bindings h | none
  let (r,u) ← assign p.strictCallback p.count (num p.rhs) t
  let (caught,value) ← consume p.strictCallback r
  let (.object i,w) ← bindings u | none
  let descriptor := (← w.node i).own (key "NaN")
  guard (descriptor = none)
  pure (⟨caught,value,descriptor,.undef⟩,w)

theorem completed (p : Program) (mem) :
    run p mem = some (expect p,realm object mem) := by
  refine repack (started ..) (repack (outer ..) ?_)
  cases p with
  | mk strict n old rhs =>
    cases strict
    · exact repack (delegated ..) rfl
    · exact repack (interrupted ..) rfl

def check (p : Program) : Bool :=
  decide ((run p zeros).map Prod.fst = some (expect p))

def Observed (p : Program) : Prop :=
  (array p.count).record.length = some p.count ∧
  ∀ mem, run p mem = some (expect p,realm object mem)

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro _
    exact ⟨(array p.count).length,completed p⟩
  · intro h
    unfold check
    rw [h.2]
    exact decide_eq_true rfl

theorem unchanged {p mem result state} (ok : run p mem = some (result,state)) :
    state.extra = mem ∧ state.node 0 = some global ∧
    state.node 1 = some object ∧ result = expect p := by
  rw [completed] at ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.WithTyped
