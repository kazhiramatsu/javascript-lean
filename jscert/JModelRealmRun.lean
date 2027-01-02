import JModelRealmCompare
import JModelEventSeries

/-!
Compose changes to the realm, actors and auxiliary bindings with
attributed prototype assertions. Each observation belongs to the
constructor that produced the value. A split preserves the event order,
the complete environment and the next identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RealmConstructor
open Test262 Test262.ProtoRealm
open GeneratorMeta (V key)
open Flow (Runs)
open Flow.Linear (Code effect machine fetch require require_iff)
variable {s t u : ProtoRealm.World} {actor : Actor} {p : ProtoRealm.Plan}
  {x : String} {c : ProtoRealm.Command} {cs xs ys : List ProtoRealm.Command}
  {es fs gs : List ProtoRealm.Event}

def transition (op : ProtoRealm.World → Option ProtoRealm.World) :
    Code ProtoRealm.World (List ProtoRealm.Event) :=
  .read fun h => fetch (op h) fun u => .write u (.done [])

theorem transition_iff {op : ProtoRealm.World → Option ProtoRealm.World} :
    Runs machine (transition op) s es t ↔ op s = some t ∧ es = [] := by
  rw [transition,Runs.read_iff]
  cases op s with
  | none => exact ⟨(fun no => by cases no),fun no => nomatch no.1⟩
  | some w =>
    rw [fetch,Runs.write_iff,Runs.done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact ⟨rfl,rfl⟩

def statement : ProtoRealm.Command → Code ProtoRealm.World (List ProtoRealm.Event)
  | .realm x l => transition fun h => h.start x l
  | .actor x l r => transition fun h => h.install x l r
  | .aux x l item => transition fun h => h.aux x l item
  | .assign x v => .read fun h =>
    fetch (h.newTarget x) fun a => (changeTarget a (v.value h.next)).bind fun _ => .done []
  | .compare dest x op ctor observed expected => compare dest x op ctor observed expected

theorem step_iff : Runs machine (statement c) s es t ↔ Step s c (es,t) := by
  cases c with
  | realm =>
    rw [statement,transition_iff]
    exact ⟨fun ⟨ran,eq⟩ => by cases eq; exact .realm ran,
      fun ok => by cases ok with | realm ran => exact ⟨ran,rfl⟩⟩
  | actor =>
    rw [statement,transition_iff]
    exact ⟨fun ⟨ran,eq⟩ => by cases eq; exact .actor ran,
      fun ok => by cases ok with | actor ran => exact ⟨ran,rfl⟩⟩
  | aux =>
    rw [statement,transition_iff]
    exact ⟨fun ⟨ran,eq⟩ => by cases eq; exact .aux ran,
      fun ok => by cases ok with | aux ran => exact ⟨ran,rfl⟩⟩
  | assign name v =>
    rw [statement,Runs.read_iff]
    constructor
    · intro ran
      cases active : s.newTarget name with
      | none => rw [active] at ran; cases ran
      | some a =>
        rw [active,fetch,Runs.bind_iff] at ran
        obtain ⟨⟨⟩,_,write,done⟩ := ran
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
        cases changed.mp write
        exact .assign active (update_target a _)
    · intro ok
      cases ok with
      | assign active _ =>
        rw [active,fetch,Runs.bind_iff]
        exact ⟨(),_,changed.mpr rfl,.done⟩
  | compare => exact compare_iff

abbrev program := EventSeries.collect statement

theorem ran_iff : Runs machine (program cs) s es t ↔ Ran s cs (es,t) := by
  induction cs generalizing es s with
  | nil =>
    rw [program,EventSeries.nil]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [program,EventSeries.cons]
    constructor
    · rintro ⟨_,_,_,one,more,rfl⟩
      exact .more (step_iff.mp one) (ih.mp more)
    · intro ok
      cases ok with
      | more one rest => exact ⟨_,_,_,step_iff.mpr one,ih.mpr rest,rfl⟩

theorem boundary :
    Ran s (xs ++ ys) (es,t) ↔ ∃ fs mid gs, Ran s xs (fs,mid) ∧ Ran mid ys (gs,t) ∧ es = fs ++ gs := by
  rw [← ran_iff,program,EventSeries.append]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr ran_iff (and_congr ran_iff Iff.rfl)

end JsProof.JSCert.Registered.RealmConstructor
