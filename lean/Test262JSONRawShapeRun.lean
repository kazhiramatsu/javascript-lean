import Test262JSONRawShapeFacts

/-! Compare the helper body against a snapshot derived from a fresh
raw value. All expected keys and spellings come from the script.
Distinct calls thread the heap, including result arrays. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawShape
open Objects
open Objects.JSONRaw (State Coherent key name frozen)
open Objects.Assign (bind_some_iff)
open Values (Text)
open GeneratorMeta (V)

structure Observer where
  own : Text
  strings : List Text
  symbols : List Text
  field : Text
  deriving Repr, Lean.ToExpr, DecidableEq

structure Example where
  input : JSONRaw.Argument
  expected : Text
  deriving Repr, Lean.ToExpr

structure Program where
  observer : Observer
  examples : List Example
  deriving Repr, Lean.ToExpr

def inspect (s : State) (i : ObjectId) : Option (Observer × Text) := do
  let obj ← s.node i
  guard obj.prototype.isNone
  let [.string k] := obj.ownKeys | none
  let some (.data (.primitive (.text xs)) ..) := obj.own (.string k) | none
  return (⟨k,[k],[],k⟩,xs)

def standard : Observer := ⟨name,[name],[],name⟩

theorem snapshot {s : State} {i xs} (node : s.node i = some (frozen xs)) :
    inspect s i = some (standard,xs) ∧ Observed s i xs := by
  refine ⟨?_,observed node⟩
  rw [inspect,node]
  rfl

def step (o : Observer) (s : State) (e : Example) : Option State := do
  let .made i t ← JSONRaw.invoke s e.input | none
  let actual ← inspect t i
  guard (decide (actual = (o,e.expected)))
  return symbols (names t)

structure Step (o : Observer) (s : State) (e : Example) (u : State) : Prop where
  matchesBody : o = standard
  fresh : ∃ i t, JSONRaw.Called s e.input (.made i t) ∧
    Observed t i e.expected ∧ u = symbols (names t)
  coherent : Coherent u

theorem stepped {o s e u} (valid : Coherent s) (ok : step o s e = some u) :
    Step o s e u := by
  unfold step at ok
  obtain ⟨result,call,ok⟩ := bind_some_iff.mp ok
  cases result with
  | made i t =>
    obtain ⟨xs,_,_,_,_,node⟩ := JSONRaw.source call
    obtain ⟨actual,read,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,eq,last⟩ := bind_some_iff.mp ok
    have expected := of_decide_eq_true (ModuleJSON.acceptedGuard eq)
    obtain ⟨computed,observation⟩ := snapshot node
    rw [computed] at read
    cases read
    have same : standard = o := congrArg Prod.fst expected
    have textEq : xs = e.expected := congrArg Prod.snd expected
    cases last
    rw [textEq] at observation
    exact ⟨same.symm,⟨i,t,JSONRaw.called call,observation,rfl⟩,
      Objects.JSONRaw.unchanged (Objects.JSONRaw.unchanged (JSONRaw.faithful valid call) _) _⟩
  | _ => cases ok

def run (o : Observer) (s : State) : List Example → Option State
  | [] => some s
  | e::xs => do run o (← step o s e) xs

inductive Sequence (o : Observer) : State → List Example → State → Prop where
  | nil : Sequence o s [] s
  | cons : Step o s e t → Sequence o t xs u → Sequence o s (e::xs) u

theorem executed {o s xs t} (valid : Coherent s) (ok : run o s xs = some t) : Sequence o s xs t := by
  induction xs generalizing s with
  | nil => cases ok;exact .nil
  | cons e es ih =>
    rw [run] at ok
    obtain ⟨u,first,rest⟩ := bind_some_iff.mp ok
    have next := stepped valid first
    exact .cons next (ih next.coherent rest)

def check (p : Program) := (run p.observer JSONRaw.initial p.examples).isSome
def Verified (p : Program) := ∃ t, Sequence p.observer JSONRaw.initial p.examples t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : run p.observer JSONRaw.initial p.examples with
  | none => rw [r] at ok; cases ok
  | some t => exact ⟨t,executed (Objects.JSONRaw.empty _) r⟩

end JsProof.Test262.JSONRawShape
