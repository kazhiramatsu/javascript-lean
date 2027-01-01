import FlowClassObserve
import Test262ClassElementsRuntime

/-!
Reads leave the heap untouched. Own-key filtering visits the original
key sequence, retaining the distinction between Object.keys and
Object.getOwnPropertyNames on the constructor prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ElementFlow
open Values Objects ClassFlow Elements
open Flow (Runs)
open Flow.Effect (Implements)

variable {α β : Type} {h t : Store}

def Reads (code : ProgramStep α) (op : Store → Option α) : Prop :=
  ∀ {s a u}, Runs machine code s a u ↔ op s = some a ∧ s = u

theorem Reads.next {x : ProgramStep α} {f : Store → Option α}
    {k : α → ProgramStep β} {b : β} (read : Reads x f) :
    Runs machine (x.bind k) h b t ↔ ∃ a, f h = some a ∧ Runs machine (k a) h b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,_,first,rest⟩
    obtain ⟨found,rfl⟩ := read.mp first
    exact ⟨a,found,rest⟩
  · rintro ⟨a,found,rest⟩
    exact ⟨_,_,read.mpr ⟨found,rfl⟩,rest⟩

theorem Reads.effect {x : ProgramStep α} {f : Store → Option α}
    (read : Reads x f) : Implements machine x (fun h => do let a ← f h; return (a,h)) := by
  intro s a u
  rw [read]
  dsimp only
  cases f s with
  | none => constructor <;> intro bad; cases bad.1; cases bad
  | some v =>
    change some v = some a ∧ s = u ↔ some (v,s) = some (a,u)
    rw [Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

def dataValue (id : ObjectId) (name : String) : ProgramStep Objects.Value :=
  choose (nameKey name) fun key =>
  fetch (fun h => h.node id) fun obj =>
  choose (obj.own key) fun
    | .data v .. => .done v
    | _ => .blocked "expected an own data property"

theorem data_value (id : ObjectId) (name : String) :
    Reads (dataValue id name) (fun h => readData h id name) := by
  intro s v u
  dsimp only
  rw [dataValue,readData]
  cases nameKey name with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some k =>
    rw [choose,fetch,Runs.read_iff]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases s.node id with
    | none =>
      constructor
      · intro bad; cases bad
      · rintro ⟨bad,_⟩; cases bad
    | some o =>
      dsimp only [choose,Option.bind_some]
      cases o.own k with
      | none =>
        constructor
        · intro bad; cases bad
        · rintro ⟨bad,_⟩; cases bad
      | some d =>
        cases d with
        | accessor =>
          constructor
          · intro bad; cases bad
          · rintro ⟨bad,_⟩; cases bad
        | data =>
          rw [Runs.done_iff]
          exact ⟨fun ⟨rfl,rfl⟩ => ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by cases a; exact ⟨rfl,b⟩⟩

theorem as_get {id : ObjectId} {name : String} {v : Objects.Value}
    (run : Runs machine (dataValue id name) h v t) (f : Calls Memory) (fuel : Nat) :
    ∃ k, nameKey name = some k ∧
      Objects.get f h id k (.object id) (fuel + 1) = some (.normal v,t) := by
  obtain ⟨found,rfl⟩ := (data_value id name).mp run
  exact through_get found f fuel

def keys (o : Object) (only : Bool) : List Key → ProgramStep (List Datum)
  | [] => .done []
  | .symbol _ :: rest => keys o only rest
  | .string k :: rest => .read fun _ =>
    if visible o only k then (keys o only rest).bind fun tail => .done (.text k :: tail)
    else keys o only rest

theorem keys_iff (o : Object) (only : Bool) (ks : List Key) :
    Implements machine (keys o only ks) (fun h => some (collect o only ks,h)) := by
  induction ks with
  | nil => exact Implements.done _
  | cons k ks ih =>
    cases k with
    | symbol => exact ih
    | string k =>
      intro s vs u
      rw [keys,Runs.read_iff,collect]
      cases visible o only k with
      | false => exact ih
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,Runs.bind_iff]
        constructor
        · rintro ⟨_,_,tail,last⟩
          cases ih.mp tail
          cases last
          rfl
        · intro ok; cases ok
          exact ⟨_,_,ih.mpr rfl,.done⟩

def ownNames (id : ObjectId) (only : Bool) : ProgramStep (List Datum) :=
  fetch (fun h => h.node id) fun o => keys o only o.ownKeys

theorem own_names (id : ObjectId) (only : Bool) :
    Reads (ownNames id only) (fun h => enumerate h id only) := by
  intro s vs u
  dsimp only
  rw [ownNames,fetch,Runs.read_iff,enumerate]
  cases s.node id with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some o =>
    rw [choose,keys_iff,Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    rfl

theorem invisible (h : Store) (a : Address) (slot : Slot) (id : ObjectId) (only : Bool)
    (vs : List Datum) :
    Runs machine (ownNames id only) (putSlot h a slot) vs (putSlot h a slot) ↔
      Runs machine (ownNames id only) h vs h := by
  rw [own_names,own_names]
  dsimp only
  rw [private_invisible,and_iff_left rfl,and_iff_left rfl]

end JsProof.Test262.Classes.ElementFlow
