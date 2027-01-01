import FlowClassElementsKeys
import FlowClassEvents

/-!
The first private field read goes through the method's lexical closure.
Each later read uses that same owner and receiver in the post-call heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ElementFlow
open Values Objects ClassFlow Elements
open Flow (Runs)
open Flow.Effect (Implements)

variable {α β : Type} {h t : Store}

theorem normal_then {x : ClassFlow.Operation α} {k : α → ProgramStep β}
    {f : Flow.ObjectEffect.Operation Memory α} {g : α → Flow.Effect.Step Store β}
    (first : Implements machine x f) (rest : ∀ a, Implements machine (k a) (g a)) :
    Implements machine (Flow.ObjectEffect.normal x k)
      (fun h => do
        let (.normal a,u) ← f h | none
        g a u) := by
  intro s a u
  rw [Flow.ObjectEffect.normal_iff]
  dsimp only
  constructor
  · rintro ⟨v,mid,head,tail⟩
    rw [first.mp head]
    exact (rest _).mp tail
  · cases result : f s with
    | none => intro absurd; cases absurd
    | some pair =>
      obtain ⟨out,mid⟩ := pair
      cases out with
      | normal v => exact fun run => ⟨v,mid,first.mpr result,(rest v).mpr run⟩
      | _ => intro absurd; cases absurd

def field (owner r : ObjectId) (label : String) : ProgramStep Datum :=
  fetch (fun h => findSlot h ⟨r,owner,label⟩) fun
    | .field d => .done d
    | _ => .blocked "expected a private field"

theorem field_iff {owner r : ObjectId} {label : String} {d : Datum} :
    Runs machine (field owner r label) h d t ↔
      findSlot h ⟨r,owner,label⟩ = some (.field d) ∧ h = t := by
  rw [field,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨slot,found,read⟩
    cases slot <;> cases read
    exact ⟨found,rfl⟩
  · rintro ⟨found,rfl⟩
    exact ⟨_,found,.done⟩

def gatherFields (owner r : ObjectId) (rest : List String) : ProgramStep (List Datum) :=
  Flow.Events.compile (field owner r) rest

theorem gather_fields (owner r : ObjectId) (rest : List String) :
    Reads (gatherFields owner r rest) (fun h => gather h owner r rest) := by
  intro s ds u
  dsimp only
  rw [gather_iff]
  induction rest generalizing ds with
  | nil =>
    constructor
    · intro run; cases run; exact ⟨.nil,rfl⟩
    · rintro ⟨ok,rfl⟩; cases ok; exact .done
  | cons label rest ih =>
    rw [gatherFields,Flow.Events.cons]
    constructor
    · rintro ⟨d,_,tail,one,more,rfl⟩
      obtain ⟨found,rfl⟩ := field_iff.mp one
      obtain ⟨values,rfl⟩ := ih.mp more
      exact ⟨.cons found values,rfl⟩
    · rintro ⟨values,rfl⟩
      cases values with
      | cons found more =>
        exact ⟨_,_,_,field_iff.mpr ⟨found,rfl⟩,ih.mpr ⟨more,rfl⟩,rfl⟩

def continueArray (owner r : ObjectId) (rest : List String) (first : Datum) :
    ProgramStep (List Datum) :=
  (gatherFields owner r rest).bind fun others => .done (first :: others)

theorem continue_array (owner r : ObjectId) (rest : List String) (first : Datum) :
    Implements machine (continueArray owner r rest first)
      (fun h => do let others ← gather h owner r rest; return (first :: others,h)) := by
  intro s ds u
  rw [continueArray,Reads.next (gather_fields owner r rest)]
  dsimp only
  cases gather s owner r rest with
  | none =>
    constructor
    · rintro ⟨_,bad,_⟩; cases bad
    · intro bad; cases bad
  | some tail =>
    constructor
    · rintro ⟨_,eq,done⟩; cases eq; cases done; rfl
    · intro done; cases done; exact ⟨_,rfl,.done⟩

def callVector (r : ObjectId) (name first : String) (rest : List String) :
    ProgramStep (List Datum) :=
  fetch (fun h => publicMethod h r name) fun id =>
  fetch (fun h => lookup id h.extra.functions) fun code =>
    if code.body = vectorBody first then
      Flow.ObjectEffect.normal (send 1 id r .undef) (continueArray code.owner r rest)
    else .blocked "unexpected vector method"

theorem call_vector (r : ObjectId) (name first : String) (rest : List String) :
    Implements machine (callVector r name first rest) (fun h => arrayCall h r name first rest) := by
  intro s ds u
  dsimp only [callVector,arrayCall,fetch]
  rw [Runs.read_iff]
  cases publicMethod s r name with
  | none => exact Implements.blocked _
  | some id =>
    rw [choose,Runs.read_iff]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases lookup id s.extra.functions with
    | none => exact Implements.blocked _
    | some code =>
      dsimp only [choose,Option.bind_some]
      by_cases good : code.body = vectorBody first
      · rw [ite_eq_left good,ite_eq_left good]
        rw [normal_then (calls 1 id r .undef) (continue_array code.owner r rest)]
        dsimp only [Option.bind_eq_bind]
        cases applyCode 1 id r .undef s with
        | none => rfl
        | some pair => obtain ⟨result,next⟩ := pair; cases result <;> rfl
      · rw [ite_eq_right good,ite_eq_right good]
        exact Implements.blocked _

end JsProof.Test262.Classes.ElementFlow
