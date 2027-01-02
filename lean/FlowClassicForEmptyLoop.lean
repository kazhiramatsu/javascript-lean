import FlowClassicForEmptyCell

/-!
Execute the loop directly on the binding store. The numeric counter
is a second representation. An exact simulation identifies every
head, hence every finite result, with its concrete binding version.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForEmptyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff Simulation)
open ClassicForEmpty (Site Store Rules selected last projection location caller)
open ForOf (Exit Scalar Fault)
variable {site : Site} {s t : Store} {v : Scalar} {strict : Bool}
  {p : ClassicForEmpty.Program} {kind : ClassicForEmpty.Context}


def counted (rules : Rules) (limit : Nat) : Actions Nat where
  init := .write 0 (.done (.ok ()))
  copy := .done (.ok ())
  test := .done (.ok (.primitive (.flag true)))
  body := .read fun k =>
    if k = limit then .done (selected rules (.stop none none))
    else .write (k+1) (.done (selected rules (.normal (some (.num k)))))
  increment := .done (.ok ())

theorem models (rules limit) :
    Models (counted rules limit) (ClassicForEmpty.loop rules limit) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro k
  change effect (counted rules limit).body k = some (ClassicForEmpty.body rules limit k)
  dsimp only [counted,effect,ClassicForEmpty.body]
  by_cases endReached : k = limit
  · rw [ite_eq_left endReached,ite_eq_left endReached];rfl
  · rw [ite_eq_right endReached,ite_eq_right endReached];rfl

def operate (strict : Bool) (rules : Rules) (limit : Nat) : Code Store Exit :=
  load.bind fun
    | .num k =>
      if k = limit then .done (selected rules (.stop none none))
      else (put strict (.num (k+1))).bind fun _ =>
        .done (selected rules (.normal (some (.num k))))
    | _ => .blocked "counter is not numeric"

def concrete (strict : Bool) (rules : Rules) (limit : Nat) : Actions Store where
  init := (put strict (.num 0)).bind fun _ => .done (.ok ())
  copy := .done (.ok ())
  test := .done (.ok (.primitive (.flag true)))
  body := operate strict rules limit
  increment := .done (.ok ())

def beginAt (site : Site) (_ : Nat) := site.holding .undef
def represent (site : Site) (k : Nat) := site.holding (.num k)

theorem simulation (site : Site) (strict : Bool) (rules : Rules) (limit : Nat) :
    Simulation (beginAt site) (represent site) (counted rules limit) (concrete strict rules limit) := by
  refine ⟨?_,StoreMap.done _ _,StoreMap.done _ _,?_,StoreMap.done _ _⟩
  · intro k
    dsimp only [concrete,beginAt]
    rw [resume,put_eq,(ClassicForEmpty.resolve site strict _ _).2];rfl
  · intro k
    dsimp only [concrete,represent,operate]
    rw [sequence,load_eq,(ClassicForEmpty.resolve site strict _ .undef).1]
    dsimp only [counted,effect,Bind.bind,Option.bind,Option.map]
    by_cases endReached : k = limit
    · rw [ite_eq_left endReached,ite_eq_left endReached];rfl
    · rw [ite_eq_right endReached,ite_eq_right endReached,resume,put_eq,
        (ClassicForEmpty.resolve site strict _ _).2];rfl

variable {rules : Rules} {limit n initial : Nat} {r : ClassicFor.Final Nat}

theorem carried :
    Execution (concrete strict rules limit) [] n (beginAt site initial)
      ⟨r.phase,r.exit,represent site r.state⟩ ↔
    ClassicFor.Execution (ClassicForEmpty.loop rules limit) [] n initial r :=
  ((simulation site strict rules limit).reflected (holding_injective site)).trans
    (execution_iff (models ..))

theorem executed (site : Site) (strict : Bool) (rules : Rules) (limit : Nat) :
    Execution (concrete strict rules limit) [] (limit+1) (site.holding .undef)
      ⟨.body,.stop none (some (ClassicForEmpty.returned rules limit)),site.holding (.num limit)⟩ :=
  (carried (site := site) (strict := strict) (r := last rules limit) (initial := 0)).mpr
    (ClassicForEmpty.execution ..)

end JsProof.Test262.ClassicForEmptyComposition
