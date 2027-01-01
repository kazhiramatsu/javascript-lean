import FlowDescriptorsAction

/-!
A successful check consumes its result but never discards its heap.
These sequencing laws let the property helpers inspect intermediate
objects and then resume their outer script in that exact store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {A : Type} {part rest : Code Unit} {f g : Store → Option Store}

def Matches (sys : Runtime) (program : Code Unit) (effect : Store → Option Store) : Prop :=
  ∀ {s t}, Runs sys program s () t ↔ effect s = some t

def follow (first second : Code Unit) : Code Unit := first.bind fun _ => second

def guarded (yes : Bool) (k : Code Unit) := follow (require yes) k

def supply (lookup : Store → Option A) (next : A → Code Unit) : Code Unit :=
  .read fun h => match lookup h with
    | some x => next x
    | none => .blocked "missing descriptor input"

def takeResult (op : Flow.Effect.Step Store A) (next : A → Code Unit) : Code Unit :=
  (Flow.Plan.action op "unsupported descriptor effect").bind next

theorem follow_iff :
    Runs sys (follow part rest) h () t ↔ ∃ mid, Runs sys part h () mid ∧ Runs sys rest mid () t := by
  rw [follow,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,a,b⟩ => ⟨_,a,b⟩,fun ⟨_,a,b⟩ => ⟨(),_,a,b⟩⟩

theorem guarded_iff {yes : Bool} :
    Runs sys (guarded yes part) h () t ↔ yes = true ∧ Runs sys part h () t := by
  rw [guarded,follow_iff]
  constructor
  · rintro ⟨_,ok,ran⟩
    obtain ⟨test,rfl⟩ := Flow.ObjectEffect.require_iff.mp ok
    exact ⟨test,ran⟩
  · rintro ⟨test,ran⟩
    exact ⟨_,Flow.ObjectEffect.require_iff.mpr ⟨test,rfl⟩,ran⟩

theorem supply_iff {get : Store → Option A} {k : A → Code Unit} :
    Runs sys (supply get k) h () t ↔ ∃ x, get h = some x ∧ Runs sys (k x) h () t := by
  rw [supply,Runs.read_iff]
  cases get h with
  | none => exact ⟨fun no => (by cases no),fun ⟨_,no,_⟩ => by cases no⟩
  | some x =>
    exact ⟨fun ok => ⟨x,rfl,ok⟩,fun ⟨_,eq,ok⟩ => by cases eq; exact ok⟩

theorem Matches.prepared (f : Store → Option Store) : Matches sys (prepare f) f :=
  fun {_ _} => Flow.ObjectEffect.prepare_iff

theorem Matches.done : Matches sys (.done ()) (fun h => some h) := by
  intro s t
  rw [Runs.done_iff,Option.some.injEq,and_iff_right rfl]

theorem Matches.blocked (why : String) : Matches sys (.blocked why) (fun _ => none) :=
  fun {_ _} => ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

theorem Matches.thenDo (a : Matches sys part f) (b : Matches sys rest g) :
    Matches sys (follow part rest) (fun s => (f s).bind g) := by
  intro s t
  rw [follow_iff]
  exact Iff.trans (exists_congr fun _ => and_congr a b) Assign.bind_some_iff.symm

theorem Matches.gate (yes : Bool) (a : Matches sys part f) :
    Matches sys (guarded yes part) (fun s => do guard yes; f s) := by
  intro s t
  rw [guarded_iff]
  exact Iff.trans (and_congr_right fun _ => a) guard_then.symm

theorem Matches.lookup (get : Store → Option A) {k : A → Code Unit} {next : A → Store → Option Store}
    (a : ∀ x, Matches sys (k x) (next x)) :
    Matches sys (supply get k) (fun h => (get h).bind fun x => next x h) := by
  intro s t
  rw [supply_iff]
  exact Iff.trans (exists_congr fun x => and_congr_right fun _ => a x) Assign.bind_some_iff.symm

theorem Matches.take (op : Flow.Effect.Step Store A) {k : A → Code Unit}
    {next : A → Store → Option Store} (a : ∀ x, Matches sys (k x) (next x)) :
    Matches sys (takeResult op k) (fun h => (op h).bind fun x => next x.1 x.2) := by
  intro s t
  rw [takeResult,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    exact Assign.bind_some_iff.mpr ⟨_,Runs.action_iff.mp first,(a _).mp tail⟩
  · intro ok
    obtain ⟨⟨x,u⟩,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact ⟨x,u,Runs.action_iff.mpr first,(a _).mpr tail⟩

theorem Matches.operand (e : DescriptorScripts.Expr) {k : V → Code Unit}
    {next : V → Store → Option Store} (a : ∀ x, Matches sys (k x) (next x)) :
    Matches sys (normal (expr e) k) (fun h => (checkValue h e).bind fun x => next x.1 x.2) := by
  intro s t
  rw [Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    exact Assign.bind_some_iff.mpr ⟨_,checkValue_iff.mpr (expr_iff.mp first),(a _).mp tail⟩
  · intro ok
    obtain ⟨⟨x,u⟩,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact ⟨x,u,expr_iff.mpr (checkValue_iff.mp first),(a _).mpr tail⟩

end JsProof.Test262.Descriptors
