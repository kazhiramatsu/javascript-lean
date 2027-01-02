import JModelRelationProbe

/-!
Resolve the base before an initializer or value comparison. A property
write retains that base across evaluation of the right expression.
Reading the tested value precedes evaluation of the expected value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OperandOrder
open Test262 Test262.RelationOrder Objects
open Flow.Linear (Code machine insist insisting fetch fetching)
open Flow.ObjectEffect (next lift atomic chain)
open Flow.Effect (Implements)
variable {h s t u : RelationOrder.Store} {strict : Bool}
  {b : Binary} {l r v : RelationOrder.V} {a : Bool} {e : Caught}
  {p : RelationOrder.Program} {src : String}

open Flow.Linear (require require_iff)
variable {id field : String} {rhs : Atom}

def onBase (id : String) (k : ObjectId → Step) : Step :=
  .read fun h => fetch (target h id) k

theorem on_base {k : ObjectId → Step} :
    Flow.Runs machine (onBase id k) h () t ↔
      ∃ i, target h id = some i ∧ Flow.Runs machine (k i) h () t := by
  rw [onBase,Flow.Runs.read_iff,fetching]

def put (id field : String) (rhs : Atom) : Step :=
  onBase id fun i =>
    normal (single rhs) fun value =>
      install fun s => write s i (key field) value

theorem put_iff :
    Flow.Runs machine (put id field rhs) h () t ↔
      Executed h (.put id field rhs) t := by
  rw [put,on_base,Executed]
  constructor
  · rintro ⟨i,found,run⟩
    obtain ⟨v,s,op,rest⟩ := normal_iff.mp run
    exact ⟨i,v,s,found,Flow.Runs.action_iff.mp op,write_iff.mp (install_iff.mp rest)⟩
  · rintro ⟨i,v,s,found,op,rest⟩
    exact ⟨i,found,normal_iff.mpr ⟨v,s,Flow.Runs.action_iff.mpr op,
      install_iff.mpr (write_iff.mpr rest)⟩⟩

def observe (id field : String) (rhs : Atom) : Step :=
  onBase id fun i =>
    normal (lift (fun h => read h i (key field))) fun value =>
      normal (single rhs) fun expected => require (value = expected) (.done ())

theorem observed :
    Flow.Runs machine (observe id field rhs) h () t ↔ inspect h id field rhs = some t := by
  rw [observe,on_base]
  constructor
  · rintro ⟨i,found,op⟩
    obtain ⟨v,s,readFirst,rest⟩ := normal_iff.mp op
    obtain ⟨u,mid,expected,agree⟩ := normal_iff.mp rest
    obtain ⟨rfl,done⟩ := require_iff.mp agree
    obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp done
    refine Assign.bind_some_iff.mpr ⟨_,found,Assign.bind_some_iff.mpr
      ⟨_,Flow.Runs.action_iff.mp readFirst,Assign.bind_some_iff.mpr
        ⟨_,Flow.Runs.action_iff.mp expected,?_⟩⟩⟩
    simp [guard]
  · intro ok
    obtain ⟨i,found,head⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨first,s⟩,got,rest⟩ := Assign.bind_some_iff.mp head
    cases first with
    | normal v =>
      obtain ⟨⟨second,u⟩,value,same⟩ := Assign.bind_some_iff.mp rest
      cases second with
      | normal x =>
        by_cases eq : v = x
        · subst x
          have last : u = t := by simpa [guard] using same
          subst t
          exact ⟨i,found,normal_iff.mpr ⟨v,s,Flow.Runs.action_iff.mpr got,
            normal_iff.mpr ⟨v,u,Flow.Runs.action_iff.mpr value,require_iff.mpr ⟨rfl,.done⟩⟩⟩⟩
        · simp [guard,eq] at same; cases same
      | _ => cases same
    | _ => cases rest

def verify : RelationOrder.Test → Step
  | .expect expr a => expect expr a
  | .agree left right => agree left right
  | .ownAbsent name k => install fun s => absentOwn s name k
  | .value name field rhs => observe name field rhs

theorem verified {q : RelationOrder.Test} :
    Flow.Runs machine (verify q) h () t ↔ Tested h q t := by
  cases q with
  | expect => exact expect_iff
  | agree => exact agree_iff
  | ownAbsent => exact install_iff
  | value => exact observed

end JsProof.JSCert.Registered.OperandOrder
