import Test262YieldOperandFlow
import Test262Reflexivity

/-!
Run the complete client. Each next creates a result with ordinary
properties. Observe the accessor count or the caught error before
resuming. All values in the with example may vary independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldOperand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)


inductive More where
  | noCheck
  | count (v : V)
  | error (typeOf constructor : V)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Seen where
  value : V
  done : V
  more : More
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  body : Body
  expected : List Seen
  deriving Repr, Lean.ToExpr

def additional (h : World) : Body → Option More
  | .withScope .. => some .noCheck
  | .getter => some (.count (num h.extra.count))
  | .absent => do
    let .object e := h.extra.caught | none
    guard (read h globalId (key "ReferenceError") = some (.object referenceCtor))
    return .error (str "object") (← read h e (key "constructor"))

def observe (h : World) (id : ObjectId) (b : Body) : Option Seen := do
  let x ← read h id (key "value")
  let done ← read h id (key "done")
  return ⟨x,done,← additional h b⟩

def run (b : Body) (s : State) : Nat → Option (List Seen × State)
  | 0 => match s.phase with
    | .closed => some ([],s)
    | _ => none
  | n+1 => do
    let (i,t) ← next s
    let item ← observe t.store i b
    let (items,u) ← run b t n
    return (item::items,u)

inductive Ran (b : Body) : State → List Seen → State → Prop where
  | closed : s.phase = .closed → Ran b s [] s
  | next : Stepped s i t → observe t.store i b = some check →
      Ran b t tail u → Ran b s (check::tail) u

theorem ran {b s n items u} (ok : run b s n = some (items,u)) : Ran b s items u := by
  induction n generalizing s items with
  | zero =>
    rw [run] at ok
    cases phase : s.phase <;> rw [phase] at ok <;> cases ok
    exact .closed phase
  | succ n ih =>
    rw [run] at ok
    obtain ⟨⟨_,t⟩,step,more⟩ := unpack ok
    obtain ⟨item,saw,more⟩ := unpack more
    obtain ⟨⟨tail,v⟩,later,eq⟩ := unpack more
    cases eq
    exact .next (stepped step) saw (ih later)

def execute (strict : Bool) (b : Body) (n : Nat) :=
  (initial strict b).bind fun s => run b s n

def outline (x y : Datum) : List Seen :=
  [⟨.primitive x,flag false,.noCheck⟩,⟨.primitive y,flag false,.noCheck⟩,
    ⟨.primitive x,flag false,.noCheck⟩,⟨.undef,flag true,.noCheck⟩]

private theorem shadowing :
    (fun (x y : Datum) => (execute false (.withScope x y) 4).map Prod.fst) =
      fun x y => some (outline x y) := by kernel_rfl

theorem around_with (x y : Datum) :
    (execute false (.withScope x y) 4).map Prod.fst = some (outline x y) ∧
    initial true (.withScope x y) = none := ⟨congrFun (congrFun shadowing x) y,rfl⟩

theorem no_get_iterator (strict : Bool) :
    ∃ t, execute strict .getter 2 = some
      ([⟨.object spy,flag false,.count (num 0)⟩,⟨.undef,flag true,.count (num 0)⟩],t) ∧
      t.store.extra.count = 0 := by
  cases strict <;> exact ⟨_,rfl,rfl⟩

theorem caught (strict : Bool) :
    (execute strict .absent 1).map Prod.fst =
      some [⟨.undef,flag true,.error (str "object") (.object referenceCtor)⟩] := by
  cases strict <;> rfl

end JsProof.Test262.YieldOperand
