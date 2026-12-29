import Test262IteratorInputsRealm

/-! Argument expressions are evaluated once. Symbol() allocates a
fresh identity even though the consumer observes only IsCallable and
IsObject. A throwing new Symbol bypasses the helper completely. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInputs
open Objects Values
open GeneratorMeta (V)
open Keyed.Constructor (nextKey)
open IteratorTrace (Memory Response root allocate array)

inductive Atom where
  | scalar (d : Datum)
  | symbol (d : Option Text)
  | newSymbol (d : Text)
  | plain
  | broken (next : Datum)
  | array
  | iterator
  | shared
  | fn
  | prototype
  deriving Repr, Lean.ToExpr

abbrev Result := Objects.Completion V × State

def lift (s : State) (r : Response) : Result := (r.1,{s with heap := r.2})

def demand (s : State) : Atom → Option Result
  | .scalar d => some (.normal (.primitive d),s)
  | .symbol d =>
    let next := Symbols.next s.symbols
    let entry := Symbols.Cell.localId s.symbols.length d
    some (.normal (.symbol next),{s with symbols := entry :: s.symbols})
  | .newSymbol _ => some (.typeError,s)
  | .plain => some <| lift s (allocate s.heap {prototype := some root})
  | .broken d =>
    some <| lift s (allocate s.heap {prototype := some root, properties := [(nextKey,.data (.primitive d) true true true)]})
  | .array => some <| lift s (array s.heap [])
  | .iterator =>
    let (v,t) := emptyIterator s.heap
    some (.normal v,{s with heap := t})
  | .shared => s.localValue.map (fun v => (.normal v,s))
  | .fn => some (.normal (.object callback),s)
  | .prototype => some (.normal (.object IteratorPlan.iterProto),s)

theorem symbol_fresh {s d i t} (made : demand s (.symbol d) = some (.normal (.symbol i),t)) :
    Symbols.atId i t.symbols = some (.localId s.symbols.length d) ∧
    Symbols.atId i s.symbols = none ∧ t.heap = s.heap := by
  cases made
  refine ⟨?_,?_,rfl⟩
  · rw [Symbols.atId,ite_eq_left rfl]
  · cases found : Symbols.atId (Symbols.next s.symbols) s.symbols with
    | none => rfl
    | some _ => exact False.elim ((Nat.lt_irrefl _) (Symbols.id_limits found).2)

theorem symbol_preempts (s : State) (d : Text) :
    demand s (.newSymbol d) = some (.typeError,s) ∧
    PrimitiveConstruct.HasConstruct (.intrinsic .symbol) ∧
    ∀ (convert : PrimitiveConstruct.Conversion) (id : ObjectId) (h : Heap Unit),
      PrimitiveConstruct.enter convert .symbol (some id) [.primitive (.text d)] h =
        (.error .typeError,h) :=
  ⟨rfl,.symbol,fun _ _ _ => PrimitiveConstruct.before_conversion ..⟩

end JsProof.Test262.IteratorInputs
