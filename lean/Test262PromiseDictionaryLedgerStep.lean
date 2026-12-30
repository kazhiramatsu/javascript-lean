import Test262PromiseDictionaryLedgerDictionary

/-!
RemainingElementsCount uses one loop sentinel and one unit for each unresolved slot. The all variant forwards an element rejection directly, including when that index has already fulfilled. The settled variant shares one slot between the two closures. Heap changes made between callbacks are explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryLedger
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

structure State where
  heap : Store
  entries : Slots := []
  scanning : Bool := true
  remaining : Nat := 1
  deriving Repr

def State.Valid (s : State) : Prop :=
  s.remaining = holes s.entries + (if s.scanning then 1 else 0)

def State.keys (s : State) := s.entries.map Entry.name

def begin (h : Store) : State := {heap:=h}
theorem begin_valid (h : Store) : (begin h).Valid := rfl

/-- The key is reserved before calling the static resolver. None of
the accepted static resolvers can expose the reserved slot to user
code before arm. During the call the unresolved count is unchanged. -/
structure Reservation where
  entries : Slots
  count : Nat
  index : Nat
  deriving Repr

def reserve (s : State) (k : Key) : Reservation :=
  ⟨s.entries ++ [⟨k,none⟩],s.remaining,s.entries.length⟩

def arm (h : Store) (r : Reservation) : State :=
  ⟨h,r.entries,true,r.count+1⟩

def State.add (s : State) (k : Key) := arm s.heap (reserve s k)
def State.close (s : State) : State := {s with scanning:=false,remaining:=s.remaining-1}

def State.fire (s : State) (op : Variant) (i : Nat) (b : Bool) (v : V) : State :=
  let incoming := materialize s.heap op b v
  ⟨incoming.2,fill s.entries i incoming.1,s.scanning,s.remaining-1⟩

inductive Event where
  | add (k : Key)
  | close
  | call (index : Nat) (reject : Bool) (value : V)
  deriving DecidableEq, Repr

inductive Signal where
  | silent
  | reject (reason : V)
  | resolve (id : ObjectId)
  deriving DecidableEq, Repr

def Signal.fires : Signal → Bool
  | .resolve _ => true
  | _ => false

abbrev Output := Signal × State

def release (s : State) : Option Output := do
  if s.remaining = 0 then
    let o ← dictionary s.entries
    let (id,h) := s.heap.allocate o
    return (.resolve id,{s with heap:=h})
  return (.silent,s)

def step (op : Variant) (s : State) : Event → Option Output
  | .add k => if s.scanning then some (.silent,s.add k) else none
  | .close => if s.scanning then release s.close else none
  | .call i b v => do
    if op = .all ∧ b then return (.reject v,s)
    let e ← locate s.entries i
    if e.value.isSome then return (.silent,s)
    release (s.fire op i b v)

inductive Step (op : Variant) (s : State) : Event → Signal → State → Prop
  | add : s.scanning = true → Step op s (.add k) .silent (s.add k)
  | close : s.scanning = true → release s.close = some (pulse,t) → Step op s .close pulse t
  | direct : (op = .all ∧ b = true) → Step op s (.call i b v) (.reject v) s
  | repeated : ¬(op = .all ∧ b = true) → locate s.entries i = some ⟨k,some old⟩ →
      Step op s (.call i b v) .silent s
  | first : ¬(op = .all ∧ b = true) → locate s.entries i = some ⟨k,none⟩ →
      release (s.fire op i b v) = some (pulse,t) → Step op s (.call i b v) pulse t

variable {op : Variant} {s t : State} {e : Event} {pulse : Signal}

theorem step_iff : step op s e = some (pulse,t) ↔ Step op s e pulse t := by
  constructor
  · intro ok
    cases e with
    | add k =>
      cases yes : s.scanning <;> rw [step,yes] at ok <;> cases ok
      exact .add yes
    | close =>
      cases yes : s.scanning with
      | false => rw [step,yes] at ok; cases ok
      | true => rw [step,yes] at ok; exact .close yes ok
    | call i b v =>
      rw [step] at ok
      by_cases direct : op = .all ∧ b = true
      · rw [ite_eq_left direct] at ok
        cases ok
        exact .direct direct
      · rw [ite_eq_right direct] at ok
        cases slot : locate s.entries i with
        | none => rw [slot] at ok; cases ok
        | some x =>
          rw [slot] at ok
          obtain ⟨k,old⟩ := x
          cases old with
          | none => exact .first direct slot ok
          | some v => cases ok; exact .repeated direct slot
  · intro proof
    cases proof with
    | add openLoop => rw [step,openLoop]; rfl
    | close openLoop fire => rw [step,openLoop]; exact fire
    | direct selected => rw [step,ite_eq_left selected]; rfl
    | repeated keep slot => rw [step,ite_eq_right keep,slot]; rfl
    | first keep slot fire => rw [step,ite_eq_right keep,slot]; exact fire
end JsProof.Test262.PromiseDictionaryLedger
