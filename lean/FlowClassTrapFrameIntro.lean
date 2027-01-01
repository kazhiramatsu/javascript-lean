import FlowClassTrapFrameSlot

/-! Build the script environment in order. A symbol data assignment to
    an ordinary pristine target is allowed before proxy allocation only. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found)

def initial : Intro → Code Unit
  | .cells xs => reserve xs
  | .scalar x v => declare x v
  | .symbol x => .read fun s =>
    (declare x (.symbol s.symbols)).bind fun _ =>
    .read fun t => .write {t with symbols := s.symbols + 1} (.done ())
  | .fresh x spec =>
    (fresh spec.start).bind fun i =>
    (declare x (.object i)).bind fun _ =>
    match spec with
    | .callable body => .read fun t =>
      .write {t with functions := (i,body) :: t.functions} (.done ())
    | .ordinary _ ps =>
      insist (ps.all fun entry => match entry.2 with | .primitive _ => true | _ => false) (.done ())
  | .array x n vs => insist (decide (vs.length ≤ n)) <|
    (array n vs).bind fun i => declare x (.object i)
  | .child x base => .read fun s =>
    fetch (s.idOf base) fun p =>
    insist (p == s.proxy || (s.data p).isSome) <|
    (fresh {prototype := some p}).bind fun i => declare x (.object i)
  | .writeSymbol x tag v => .read fun s => insist (s.proxy == 0) <|
    fetch (s.idOf x) fun i =>
    fetch (s.ordinary i) fun o =>
    insist (o.prototype == some 0 && o.extensible) <|
    fetch (lookup s.vars tag) fun
    | .symbol a => .write (s.replace i (o.put (.symbol a) (.fresh v))) (.done ())
    | _ => .blocked "expected a symbol key"

theorem initial_effect (init s) : effect (initial init) s = (s.initial init).map receipt := by
  cases init with
  | cells => exact reserve_effect ..
  | scalar => exact declare_effect ..
  | symbol x =>
    rw [initial,effect,StoreState.initial]
    apply Flow.Linear.Framed.then_heap (declare_effect ..)
    intro t
    rfl
  | fresh x spec =>
    rw [initial,sequence,fresh_effect,StoreState.initial]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply Flow.Linear.Framed.then_heap (declare_effect ..)
    intro t
    cases spec with
    | callable => rfl
    | ordinary => apply allow; intro _; rfl
  | array x n vs =>
    rw [initial,StoreState.initial]
    apply Flow.Linear.Gate.given
    intro _
    rw [sequence,array_effect]
    exact declare_effect ..
  | child x base =>
    rw [initial,effect,StoreState.initial]
    apply found
    intro p
    apply allow
    intro _
    rw [sequence,fresh_effect]
    exact declare_effect ..
  | writeSymbol =>
    rw [initial,effect,StoreState.initial]
    apply allow
    intro _
    apply found
    intro i
    apply found
    intro o
    apply allow
    intro _
    apply found
    intro v
    cases v <;> rfl

def prepare : List Intro → Code Unit := Flow.Series.compile initial

theorem prepare_effect (xs s) :
    effect (prepare xs) s = (s.prepare xs).map receipt :=
  Flow.Linear.Commands.series (walk := StoreState.prepare)
    initial_effect (fun _ => rfl) (fun _ _ _ => rfl) s xs

end JsProof.Test262.ProxyCall.TrapFlow
