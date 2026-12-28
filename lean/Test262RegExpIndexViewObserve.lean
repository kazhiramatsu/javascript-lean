import Test262RegExpIndexViewQuery

/-! Iterate all observations over the same heap. The source array,
its optional indices and successive pairs remain distinct references. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView
open Objects
open StringScripts (State)

inductive Query where
  | own (expected : Bool)
  | on (source : Base) (action : Action)
  deriving Repr, Lean.ToExpr

def verify (r : Reply) : Query → Bool
  | .own b => owns r b
  | .on source action =>
    match baseId r source with
    | some i => inspect r i action
    | none => false

def Observed (r : Reply) : Query → Prop
  | .own b => (ownName r.id).Read r.heap ∧
      ∀ conv : Conversion.Operations State,
        OwnCheck.Probe.Checked conv Symbols.Constant.toPrimitive.id (visible r) .hasOwnProperty
          (.object r.id) (GeneratorMeta.str "indices") r.heap (.normal (.primitive (.flag b)),r.heap)
  | .on source action => ∃ i, Ref r source i ∧ Inspected r i action

theorem observed (ok : verify r q = true) : Observed r q := by
  cases q with
  | own => exact owned ok
  | on source action =>
    rw [verify] at ok
    split at ok
    next i yes => exact ⟨i,reference yes,inspected ok⟩
    next => cases ok

inductive SawAll (r : Reply) : List Query → Prop where
  | nil : SawAll r []
  | more : Observed r q → SawAll r qs → SawAll r (q :: qs)

theorem seen (ok : qs.all (verify r) = true) : SawAll r qs := by
  induction qs with
  | nil => exact .nil
  | cons _ _ ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (observed one) (ih tail)

structure Program where
  input : Input
  queries : List Query
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  match invoke p.input with
  | none => false
  | some r => p.queries.all (verify r)

def Verified (p : Program) :=
  ∃ r, Executed p.input r ∧ SawAll r p.queries

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next r hit => exact ⟨r,executed hit,seen ok⟩

end JsProof.Test262.RegExpIndexView
