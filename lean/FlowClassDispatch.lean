import Test262ClassCall
import FlowObjectAccept

/-!
Class bodies use machine requests. The receiver and the lexical private
owner need not coincide. The depth is the source profile's call budget.
A missing body or exhausted budget blocks, but a language exception is
a completion that the caller can observe in the changed store.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

structure Dispatch where
  depth : Nat
  method : ObjectId
  receiver : ObjectId
  argument : Datum

abbrev Reply := Objects.Completion Datum
abbrev ProgramStep := Plan Store Dispatch Reply
abbrev Operation := Flow.ObjectEffect.Code Memory Dispatch Reply
abbrev System := Flow.System Store Dispatch Reply

variable {α β : Type} {sys : System}

theorem pair_iff {a b : α × β} : a = b ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  rw [Prod.mk.injEq]

def send (n : Nat) (id receiver : ObjectId) (arg : Datum) : Operation Datum :=
  .send ⟨n,id,receiver,arg⟩

def CallsAt (sys : System) (n : Nat) : Prop :=
  ∀ id receiver arg, Implements sys (send n id receiver arg) (applyCode n id receiver arg)

def choose (input : Option α) (k : α → ProgramStep β) : ProgramStep β :=
  match input with
  | some a => k a
  | none => .blocked "missing class input"

theorem choose_iff {o : Option α} {k : α → ProgramStep β} {s t : Store} {b : β} :
    Runs sys (choose o k) s b t ↔ ∃ a, o = some a ∧ Runs sys (k a) s b t := by
  cases o with
  | none => exact ⟨fun q => (by cases q),fun ⟨_,absurd,_⟩ => by cases absurd⟩
  | some a => exact ⟨fun q => ⟨a,rfl,q⟩,fun ⟨_,e,q⟩ => by cases e; exact q⟩

def transform (x : ProgramStep α) (f : α × Store → β × Store) : ProgramStep β :=
  x.bind fun a => .read fun h => .write (f (a,h)).2 (.done (f (a,h)).1)

theorem transform_iff {x : ProgramStep α} {f : α × Store → β × Store}
    {s t : Store} {b : β} :
    Runs sys (transform x f) s b t ↔ ∃ a u, Runs sys x s a u ∧ f (a,u) = (b,t) := by
  rw [transform,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,head,tail⟩
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at tail
    exact ⟨a,u,head,pair_iff.mpr tail⟩
  · rintro ⟨a,u,head,tail⟩
    exact ⟨a,u,head,Runs.read_iff.mpr (Runs.write_iff.mpr (Runs.done_iff.mpr
      (pair_iff.mp tail)))⟩

theorem transformed {x : ProgramStep α} {f : Flow.Effect.Step Store α}
    (h : Implements sys x f) (g : α × Store → β × Store) :
    Implements sys (transform x g) (fun s => (f s).map g) := by
  intro s b t
  dsimp only
  rw [transform_iff]
  constructor
  · rintro ⟨a,u,first,last⟩
    rw [h.mp first,Option.map_some,last]
  · cases eq : f s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨a,u⟩ := pair
      exact fun ok => ⟨a,u,h.mpr eq,Option.some.inj ok⟩

def readSlot (n : Nat) (a : Address) : Operation Datum :=
  .read fun h => match findSlot h a with
    | none | some (.setter _) => .done .typeError
    | some (.field v) => .done (.normal v)
    | some (.getter i) | some (.accessor i _) => send n i a.receiver .undef
    | some (.method _) => .blocked "private method as primitive"

def writeSlot (n : Nat) (a : Address) (v : Datum) : Operation Datum :=
  .read fun h => match findSlot h a with
    | none | some (.method _) | some (.getter _) => .done .typeError
    | some (.field _) => .write (putSlot h a (.field v)) (.done (.normal v))
    | some (.setter i) | some (.accessor _ i) =>
      transform (send n i a.receiver v) (fun out => Outcome.map (fun _ => v) out)

def callSlot (n : Nat) (a : Address) (v : Datum) : Operation Datum :=
  .read fun h => match findSlot h a with
    | some (.method i) => send n i a.receiver v
    | some (.getter i) | some (.accessor i _) =>
      Flow.ObjectEffect.next (send n i a.receiver .undef) (fun _ => .done .typeError)
    | _ => .done .typeError

def Invokes (sys : System) (n : Nat) (f : Apply) : Prop :=
  ∀ id receiver arg, Implements sys (send n id receiver arg) (f id receiver arg)

theorem read_slot_with {n : Nat} {f : Apply} (ih : Invokes sys n f) (a : Address) :
    Implements sys (readSlot n a) (fun h => privateRead f h a) := by
  intro h out t
  dsimp only
  rw [readSlot,Runs.read_iff,privateRead]
  cases findSlot h a with
  | none => exact Implements.done _
  | some slot =>
    cases slot with
    | method => exact Implements.blocked _
    | field | setter => exact Implements.done _
    | getter | accessor => exact ih _ _ _

theorem write_slot_with {n : Nat} {f : Apply} (ih : Invokes sys n f) (a : Address) (v : Datum) :
    Implements sys (writeSlot n a v) (fun h => privateWrite f h a v) := by
  intro h out t
  dsimp only
  rw [writeSlot,Runs.read_iff,privateWrite]
  cases findSlot h a with
  | none => exact Implements.done _
  | some slot =>
    cases slot with
    | field =>
      rw [Runs.write_iff]
      exact Implements.done _
    | method | getter => exact Implements.done _
    | setter i | accessor _ i =>
      rw [transformed (ih i _ _) (fun out => Outcome.map (fun _ => v) out)]
      dsimp only
      cases f i a.receiver v h <;> rfl

theorem call_slot_with {n : Nat} {f : Apply} (ih : Invokes sys n f) (a : Address) (v : Datum) :
    Implements sys (callSlot n a v) (fun h => privateCall f h a v) := by
  intro h out t
  dsimp only
  rw [callSlot,Runs.read_iff,privateCall]
  cases findSlot h a with
  | none => exact Implements.done _
  | some slot =>
    cases slot with
    | method => exact ih _ _ _
    | field | setter => exact Implements.done _
    | getter i | accessor i _ =>
      exact Flow.ObjectEffect.chain (ih i a.receiver .undef)
        (fun _ => Implements.done (.typeError : Objects.Completion Datum))

theorem read_slot {n : Nat} (ih : CallsAt sys n) (a : Address) :
    Implements sys (readSlot n a) (fun h => privateRead (applyCode n) h a) :=
  read_slot_with (f := applyCode n) ih a

theorem write_slot {n : Nat} (ih : CallsAt sys n) (a : Address) (v : Datum) :
    Implements sys (writeSlot n a v) (fun h => privateWrite (applyCode n) h a v) :=
  write_slot_with (f := applyCode n) ih a v

theorem call_slot {n : Nat} (ih : CallsAt sys n) (a : Address) (v : Datum) :
    Implements sys (callSlot n a v) (fun h => privateCall (applyCode n) h a v) :=
  call_slot_with (f := applyCode n) ih a v

end JsProof.Test262.Classes.ClassFlow
