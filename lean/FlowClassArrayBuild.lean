import FlowClassSearchTerm
import FlowClassSearchWrite
import Test262Array

/-! Evaluate each slot and each argument on the updated heap. A
    hole does no work, unlike a wrapper expression allocating an object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayScripts.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code Realm

def atom : Atom → Code V
  | .literal p => .done (.primitive p.value)
  | .box p => emit fun h => box h p.value
  | .localRef name => .read fun h => fetch (lookup h name) .done

theorem atom_effect (a h) : effect (atom a) h = a.eval h := by
  cases a with
  | literal | box => rfl
  | localRef id => rw [atom,Atom.eval,effect]; cases lookup h id <;> rfl

def slot : Option Atom → Code (Option V)
  | none => .done none
  | some a => (atom a).bind fun v => .done (some v)

theorem slots_effect (items h) :
    effect (Flow.Events.compile slot items) h = elements h items := by
  induction items generalizing h with
  | nil => rfl
  | cons a rest ih =>
    rw [Flow.Events.compile]
    cases a with
    | none =>
      rw [slot,elements,sequence]
      dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
      apply receiving (ih h)
      intros
      rfl
    | some t =>
      rw [slot,elements,sequence,sequence,atom_effect]
      cases t.eval h with
      | none => rfl
      | some pair =>
        obtain ⟨_,s⟩ := pair
        dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
        apply receiving (ih s)
        intros
        rfl

def args (xs : List Atom) : Code (List V) := Flow.Events.compile atom xs

theorem args_effect (xs h) : effect (args xs) h = arguments h xs :=
  Flow.Linear.Gate.collected atom_effect (fun _ => rfl) (fun _ _ _ => rfl) xs h

def construct (xs : List Atom) : Code (Option Object) :=
  (args xs).bind fun vs => .done (Arrays.construct (some arrayProto) vs)

theorem construct_iff {xs h o t} :
    Runs machine (construct xs) h o t ↔
      ∃ vs, arguments h xs = some (vs,t) ∧ Arrays.Constructs (some arrayProto) vs o := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨vs,u,ran,done⟩
    cases done
    rw [Flow.Linear.runs_iff,args_effect] at ran
    exact ⟨vs,ran,Arrays.construct_iff.mp rfl⟩
  · rintro ⟨vs,ran,ok⟩
    rw [← Arrays.construct_iff.mpr ok]
    exact ⟨_,_,by rw [Flow.Linear.runs_iff,args_effect]; exact ran,.done⟩

def base : Base → Code V
  | .atom a => atom a
  | .builtin b => .done (.object b.id)
  | .literal xs => (Flow.Events.compile slot xs).bind SearchScripts.SearchFlow.literalArray
  | .invoke _ xs => (construct xs).bind fun o => fetch o SearchScripts.SearchFlow.allocate

theorem base_effect (b h) : effect (base b) h = b.eval h := by
  cases b with
  | atom a => exact atom_effect a h
  | builtin => rfl
  | literal xs =>
    rw [base,Base.eval]
    apply receiving (slots_effect xs h)
    intro vs t
    apply Reads.visit
    intros
    rfl
  | invoke ctor xs =>
    rw [base,construct,sequence,sequence,args_effect,Base.eval]
    cases arguments h xs with
    | none => rfl
    | some pair =>
      obtain ⟨vs,t⟩ := pair
      dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
      apply Reads.visit
      intros
      rfl

theorem literal {items h v t} (ran : Runs machine (base (.literal items)) h v t) :
    ∃ vs next o id, Runs machine (Flow.Events.compile slot items) h vs next ∧
      allocate next o = (v,t) ∧ v = .object id ∧ next.node id = none ∧ t.node id = some o ∧
      o.prototype = some arrayProto ∧ Arrays.lengthOf o = some (vs.length,true) ∧
      ∀ n, n < Arrays.maxLength →
        o.own (Assign.indexKey n) = (Arrays.slot vs n).map Descriptor.fresh := by
  rw [Flow.Linear.runs_iff,base_effect] at ran
  obtain ⟨vs,next,o,id,vals,facts⟩ := literal_slot ran
  exact ⟨vs,next,o,id,by rw [Flow.Linear.runs_iff,slots_effect]; exact vals,facts⟩

end JsProof.Test262.ArrayScripts.ArrayFlow
