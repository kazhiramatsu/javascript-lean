import Test262IteratorTrapLog

/-! Caller, validation and IteratorClose are ordered independently
of the expected log. For a non-callable callback, validation rejects
without first getting the next method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorTrap
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory data required)
open IteratorInputs (context)
open IteratorPlan (Method)
open Iteration.ProxyGuard (enter Entered)
open Assignment.Closing (returnKey invoke)

def functionMethod (m : Method) : Bool :=
  match required m with
  | .function => true
  | _ => false

theorem functional {m} (ok : functionMethod m = true) :
    required m = .function := by cases m <;> first | rfl | cases ok

def run (g : Graph) (h : Memory) (m : Method) (d : Datum) : Option Memory := do
  let (.normal (.object f),t) ← Iteration.ProxyGuard.read (proxy g) context g.proxy h
    (key m.label) | none
  guard (decide (f = m.id) && functionMethod m)
  let (.typeError,z) ← enter (proxy g) context .fixed .function t (.primitive d) g.proxy | none
  guard (!(data z).invalid)
  return z

def Observed (g : Graph) (h : Memory) (m : Method) (d : Datum) (z : Memory) :=
  ∃ t got, Iteration.ProxyGuard.read (proxy g) context g.proxy h (key m.label) =
      some (.normal (.object m.id),t) ∧ required m = .function ∧
    Entered (proxy g) context .fixed .function t (.primitive d) g.proxy (.typeError,z) ∧
    Iteration.ProxyGuard.read (proxy g) context g.proxy t returnKey = some got ∧
    z = (invoke context.hooks g.proxy got).2 ∧ (data z).invalid = false

theorem observed {g h m d z} (ok : run g h m d = some z) : Observed g h m d z := by
  obtain ⟨⟨tag,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal v =>
    cases v with
    | object f =>
      obtain ⟨_,tested,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨same,method⟩ := Bool.and_eq_true_iff.mp (guarded tested)
      rw [of_decide_eq_true same] at first
      obtain ⟨⟨result,u⟩,called,tail⟩ := Assign.bind_some_iff.mp rest
      cases result with
      | typeError =>
        obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨got,read,finished⟩ := (Iteration.ProxyGuard.invalid_iff
          (show context.callable t (.primitive d) = false from rfl)).mp called
        cases eq
        exact ⟨t,got,first,functional method,Iteration.ProxyGuard.enter_iff.mp called,read,
          congrArg Prod.snd finished,IteratorTrace.false_of_guard valid⟩
      | _ => cases tail
    | _ => cases rest
  | _ => cases rest

structure Program where
  method : Method
  arg : Datum
  typeError : Bool
  expected : List Text
  deriving Repr, Lean.ToExpr

def texts (xs : List Text) := xs.map fun s => Objects.Value.primitive (.text s)

def check (p : Program) :=
  setup.any fun pair => (run pair.1 pair.2 p.method p.arg).any fun z =>
    p.typeError &&
      decide (IteratorStream.readArray z pair.1.relay.log = some (texts p.expected))

def Verified (p : Program) :=
  ∃ g h z, Prepared g h ∧ Observed g h p.method p.arg z ∧ p.typeError = true ∧
    IteratorStream.readArray z g.relay.log = some (texts p.expected)

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases first : setup with
  | none => rw [first] at ok; cases ok
  | some pair =>
    obtain ⟨g,h⟩ := pair
    rw [first] at ok
    change (run g h p.method p.arg).any (fun z => p.typeError &&
      decide (IteratorStream.readArray z g.relay.log = some (texts p.expected))) = true at ok
    cases result : run g h p.method p.arg with
    | none => rw [result] at ok; cases ok
    | some z =>
      rw [result] at ok
      obtain ⟨caught,same⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨g,h,z,prepared first,observed result,caught,of_decide_eq_true same⟩

end JsProof.Test262.IteratorTrap
