import FlowClassOrdinaryLookup
import ObjectPrototypeAPI

/-! OrdinarySetPrototypeOf. Read one link per step. The same edge is
    accepted on a non-extensible object. Cycle detection and missing
    nodes have different outcomes and only success can replace a node. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PrototypeGraph
open Objects (Heap ObjectId Object)
open Objects.Prototypes (replace encode decode)
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}

def walk (target : ObjectId) : Option ObjectId → Nat → Plan (Heap S) Q R Bool
  | none,_ => .done false
  | some _,0 => .blocked "prototype walk exhausted"
  | some id,n+1 =>
    if id = target then .done true
    else .read fun h =>
      match h.node id with
      | none => .blocked "missing prototype"
      | some o => walk target o.prototype n

theorem walk_iff (target proto fuel) :
    Implements sys (walk target proto fuel)
      (fun h => (Objects.Prototypes.walk h target proto fuel).map (fun b => (b,h))) := by
  induction fuel generalizing proto with
  | zero =>
    cases proto with
    | none => exact Implements.done _
    | some => exact Implements.blocked _
  | succ n ih =>
    cases proto with
    | none => exact Implements.done _
    | some id =>
      intro h b t
      dsimp only [walk,Objects.Prototypes.walk]
      by_cases eq : id = target
      · rw [ite_eq_left eq,ite_eq_left eq]
        exact Implements.done true
      · rw [ite_eq_right eq,ite_eq_right eq,Runs.read_iff]
        cases h.node id with
        | none => exact Implements.blocked _
        | some o => exact ih o.prototype

def set (target : ObjectId) (proto : Option ObjectId) : Code S Q R Bool :=
  .read fun h =>
  match h.node target with
  | none => .blocked "missing target"
  | some obj =>
    if proto = obj.prototype then .done (.normal true)
    else if obj.extensible then
      (walk target proto h.nodes.length).bind fun
        | true => .done (.normal false)
        | false => .write (replace h target obj proto) (.done (.normal true))
    else .done (.normal false)

theorem set_iff (target proto) :
    Implements sys (set target proto) (fun h => Objects.Prototypes.set h target proto) := by
  intro h b t
  dsimp only [set,Objects.Prototypes.set]
  rw [Runs.read_iff]
  cases h.node target with
  | none => exact Implements.blocked _
  | some obj =>
    dsimp only
    by_cases same : proto = obj.prototype
    · rw [ite_eq_left same,ite_eq_left same]; exact Implements.done _
    · rw [ite_eq_right same,ite_eq_right same]
      cases obj.extensible with
      | false => exact Implements.done _
      | true =>
        rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true),Runs.bind_iff]
        constructor
        · rintro ⟨hit,u,first,more⟩
          have inspected := (walk_iff ..).mp first
          dsimp only at inspected
          cases found : Objects.Prototypes.walk h target proto h.nodes.length with
          | none => rw [found] at inspected; cases inspected
          | some hit =>
            rw [found] at inspected
            cases inspected
            cases hit with
            | true => cases more; rfl
            | false => cases more with | write done => cases done; rfl
        · intro ok
          cases found : Objects.Prototypes.walk h target proto h.nodes.length with
          | none => rw [found] at ok; cases ok
          | some hit =>
            rw [found] at ok
            refine ⟨hit,h,(walk_iff ..).mpr ?_,?_⟩
            · dsimp only; rw [found]; rfl
            · cases hit with
              | true => cases ok; exact .done
              | false => cases ok; exact .write .done

end JsProof.Flow.PrototypeGraph
