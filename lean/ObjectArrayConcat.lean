import ObjectArrayConcatRun

/-! A concat call obtains a receiver object and allocates the result
through ArraySpeciesCreate before consulting any spreadability flag.
A normal result discloses every completed segment and the final length. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayConcat

variable {S : Type}

def beginCall (ops : Ops S) (h : Heap S) (value : Value) :
    Option (Outcome S (ObjectId × ObjectId)) :=
  (ArraySearch.toObject ops.range.edit.base h value).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (ops.range.edit.allocate t i 0).map (Outcome.map fun target => (i,target))

def invoke (ops : Ops S) (h : Heap S) (receiver : Value) (args : List Value)
    (budget : Nat) : Option (Outcome S Value) :=
  (beginCall ops h receiver).bind fun started =>
    Outcome.bind started fun pair t => visit ops pair.2 budget t 0 (.object pair.1 :: args)

inductive Executes (ops : Ops S) (h : Heap S) (receiver : Value) (args : List Value) :
    Outcome S Value → Nat → Prop where
  | typeError : beginCall ops h receiver = some (.typeError,t) →
      Executes ops h receiver args (.typeError,t) 0
  | thrown : beginCall ops h receiver = some (.throwValue e,t) →
      Executes ops h receiver args (.throwValue e,t) 0
  | run : beginCall ops h receiver = some (.normal (i,target),t) →
      Visits ops target t 0 (.object i :: args) out work → Executes ops h receiver args out work

variable {ops : Ops S} {h t u : Heap S} {receiver e : Value} {args : List Value}
  {i target work amount budget : Nat} {out other : Outcome S Value}

theorem begin_iff :
    beginCall ops h receiver = some (.normal (i,target),t) ↔
      ∃ boxed, ArraySearch.toObject ops.range.edit.base h receiver = some (.normal i,boxed) ∧
        ops.range.edit.allocate boxed i 0 = some (.normal target,t) := by
  constructor
  · intro ok
    obtain ⟨⟨reply,middle⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
    cases reply with
    | normal j =>
      obtain ⟨⟨result,after⟩,allocated,done⟩ := Assign.map_some rest
      cases result with
      | normal => cases done; exact ⟨middle,seen,allocated⟩
      | _ => cases done
    | _ => cases rest
  · rintro ⟨boxed,seen,allocated⟩
    rw [beginCall,seen]
    dsimp only [Option.bind,Outcome.bind]
    rw [allocated]
    rfl

theorem species_throws
    (box : ArraySearch.toObject ops.range.edit.base h receiver = some (.normal i,t))
    (raised : ops.range.edit.allocate t i 0 = some (.throwValue e,u)) :
    invoke ops h receiver args budget = some (.throwValue e,u) := by
  rw [invoke,beginCall,box]
  dsimp only [Option.bind,Outcome.bind]
  rw [raised]
  rfl

theorem invoke_iff : invoke ops h receiver args budget = some out ↔
    ∃ work, Executes ops h receiver args out work ∧ work ≤ budget := by
  constructor
  · intro ok
    obtain ⟨⟨reply,next⟩,allocated,rest⟩ := Assign.bind_some_iff.mp ok
    cases reply with
    | normal pair =>
      obtain ⟨i,target⟩ := pair
      obtain ⟨width,reads,enough⟩ := (visit_iff (Nat.zero_le budget)).mp rest
      exact ⟨width,.run allocated reads,enough⟩
    | typeError => cases rest; exact ⟨_,.typeError allocated,Nat.zero_le _⟩
    | throwValue => cases rest; exact ⟨_,.thrown allocated,Nat.zero_le _⟩
  · rintro ⟨work,steps,enough⟩
    cases steps with
    | typeError start | thrown start => rw [invoke,start]; rfl
    | run ready reads => rw [invoke,ready]; exact reads.complete enough

theorem Executes.deterministic (left : Executes ops h receiver args out work)
    (right : Executes ops h receiver args other amount) : out = other :=
  Option.some.inj ((invoke_iff.mpr ⟨_,left,Nat.le_add_right _ amount⟩).symm.trans
    (invoke_iff.mpr ⟨_,right,Nat.le_add_left _ work⟩))

theorem Executes.upper (ok : Executes ops h receiver args out work) : work ≤ ArraySearch.limit := by
  cases ok with
  | run _ visits => exact visits.upper (Nat.zero_le _)
  | _ => exact Nat.zero_le _

theorem Executes.success {v : Value}
    (ok : Executes ops h receiver args (.normal v,t) work) :
    ∃ i target boxed ready final,
      ArraySearch.toObject ops.range.edit.base h receiver = some (.normal i,boxed) ∧
      ops.range.edit.allocate boxed i 0 = some (.normal target,ready) ∧
      All ops target ready 0 (.object i :: args) final work ∧
      ops.range.edit.put final target Assign.lengthKey (ArrayCallback.indexValue work) =
        some (.normal (),t) ∧ v = .object target := by
  cases ok with
  | run prepared visits =>
    obtain ⟨boxed,got,allocated⟩ := begin_iff.mp prepared
    obtain ⟨returned,final,all,last⟩ := visits.success
    exact ⟨_,_,boxed,_,final,got,allocated,all,last,returned⟩

end JsProof.Objects.ArrayConcat
