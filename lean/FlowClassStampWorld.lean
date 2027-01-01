import FlowClassStampSetup
import FlowClassStampGet
import FlowComponent

/-!
The proxy component owns the public object nodes and the access log.
The class component owns the same nodes and private storage. Each sees
the previous component's heap changes and preserves the other's extras.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

inductive Route where
  | body (op : ClassFlow.Dispatch)
  | proxy (op : Query)

inductive Reply where
  | body (out : ClassFlow.Reply)
  | proxy (out : Result)

abbrev Task := Flow.Plan World Route Reply

def bodyPart : Flow.Component Store ClassFlow.Dispatch ClassFlow.Reply World Route Reply where
  view := World.heap
  put := fun w h => {w with heap := h}
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .body
  pack := .body
  unpack := fun | .body x => some x | .proxy _ => none
  roundtrip := fun _ => rfl

def proxyPart : Flow.Component View Query Result World Route Reply where
  view := World.view
  put := World.update
  read_put := fun _ _ => rfl
  put_read := fun _ => rfl
  last := fun _ _ _ => rfl
  send := .proxy
  pack := .proxy
  unpack := fun | .proxy x => some x | .body _ => none
  roundtrip := fun _ => rfl

def expand : Flow.Expansion World Route Reply
  | .body op => bodyPart.lift .body (ClassFlow.expand op)
  | .proxy op => proxyPart.lift .proxy (handle op)

abbrev machine := Flow.plain expand

theorem body_fits : bodyPart.Fits ClassFlow.machine machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem proxy_fits : proxyPart.Fits inspect machine :=
  ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

variable {α β : Type} {s t : World} {a : α} {b : β}

def body (op : ProgramStep α) : Task α := bodyPart.lift id op

theorem body_iff {op : ProgramStep α} :
    Runs machine (body op) s a t ↔
      ∃ u, Runs ClassFlow.machine op s.heap a u ∧ {s with heap := u} = t := by
  rw [body,body_fits.iff]
  exact ⟨fun ⟨_,_,run,rfl,eq⟩ => ⟨_,run,eq⟩,fun ⟨_,run,eq⟩ => ⟨_,_,run,rfl,eq⟩⟩

theorem body_bind {op : ProgramStep α} {k : α → Task β} :
    Runs machine ((body op).bind k) s b t ↔ ∃ v u,
      Runs ClassFlow.machine op s.heap v u ∧ Runs machine (k v) ({s with heap := u}) b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    obtain ⟨_,run,rfl⟩ := body_iff.mp start
    exact ⟨_,_,run,last⟩
  · rintro ⟨_,_,run,last⟩; exact ⟨_,_,body_iff.mpr ⟨_,run,rfl⟩,last⟩

def proxy (op : Probe α) : Task α := proxyPart.lift id op

theorem proxy_iff {op : Probe α} :
    Runs machine (proxy op) s a t ↔
      ∃ u, Runs inspect op s.view a u ∧ s.update u = t := by
  rw [proxy,proxy_fits.iff]
  exact ⟨fun ⟨_,_,run,rfl,eq⟩ => ⟨_,run,eq⟩,fun ⟨_,run,eq⟩ => ⟨_,_,run,rfl,eq⟩⟩

theorem proxy_bind {op : Probe α} {k : α → Task β} :
    Runs machine ((proxy op).bind k) s b t ↔ ∃ v u,
      Runs inspect op s.view v u ∧ Runs machine (k v) (s.update u) b t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,start,last⟩
    obtain ⟨_,run,rfl⟩ := proxy_iff.mp start
    exact ⟨_,_,run,last⟩
  · rintro ⟨_,_,run,last⟩; exact ⟨_,_,proxy_iff.mpr ⟨_,run,rfl⟩,last⟩

def fetch (f : World → Option α) (k : α → Task β) : Task β :=
  .read fun w =>
    match f w with
    | some v => k v
    | none => .blocked "missing class input"

theorem fetch_iff {f : World → Option α} {k : α → Task β} :
    Runs machine (fetch f k) s b t ↔ ∃ v, f s = some v ∧ Runs machine (k v) s b t := by
  rw [fetch,Runs.read_iff]
  cases f s with
  | none => exact ⟨fun q => (by cases q),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some v => exact ⟨fun ran => ⟨v,rfl,ran⟩,fun ⟨_,eq,ran⟩ => by cases eq; exact ran⟩

end JsProof.Test262.Classes.StampFlow
