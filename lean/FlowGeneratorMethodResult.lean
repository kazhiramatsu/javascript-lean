import FlowGeneratorMethodResume

/-!
Both saved and inline iterator results expose the same ordinary own
properties. An inline result first runs the generator and observes its
new state. Abrupt results are reserved for the exception command.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

open GeneratorMethod (Invoked Reply Answer Slot Initial Initialized Observed Term)

variable {h t : Memory} {A : Type}

def receive (n : Next) (select : Reply → A) : Task (Answer A) :=
  (invoke n).bind fun d =>
    match d.result with
    | .typeError => .blocked "normal iterator result expected"
    | .normal r => .done ⟨select r,d.memory,[d.event]⟩

theorem receive_iff {n : Next} {select : Reply → A} {a : Answer A} :
    Runs machine (receive n select) h a t ↔
      ∃ v r, Invoked h n ⟨v,.normal r,t⟩ ∧ a = ⟨select r,t,[.next v (.normal r)]⟩ := by
  rw [receive,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,c,u⟩,_,head,last⟩
    obtain ⟨inv,rfl⟩ := invoke_iff.mp head
    cases c with
    | typeError => cases last
    | normal r => cases last; exact ⟨v,r,inv,rfl⟩
  · rintro ⟨v,r,inv,rfl⟩
    exact ⟨_,_,invoke_iff.mpr ⟨inv,rfl⟩,.done⟩

def initial : Initial → Task (Answer Slot)
  | .object => .read fun s =>
    let u := {s with nextId := s.nextId + 1}
    .write u (.done ⟨.data (.object s.nextId),u,[]⟩)
  | .constant v => .read fun s => .done ⟨.data (.primitive v),s,[]⟩
  | .start c => .read fun s => fetch (c.start s) fun r => .done ⟨.iterator r,s,[]⟩
  | .resume n => receive n Slot.reply

theorem initial_iff {e : Initial} {a : Answer Slot} :
    Runs machine (initial e) h a t ↔ Initialized h e a ∧ t = a.memory := by
  constructor
  · intro run
    cases e with
    | object =>
      cases Runs.write_iff.mp (Runs.read_iff.mp run)
      exact ⟨.object,rfl⟩
    | constant => cases Runs.read_iff.mp run; exact ⟨.constant,rfl⟩
    | start =>
      obtain ⟨s,created,result⟩ := fetch_iff.mp (Runs.read_iff.mp run)
      obtain ⟨_,_,_,_,_,rfl⟩ := GeneratorMethod.Call.lazy created
      cases result
      exact ⟨.start created,rfl⟩
    | resume =>
      obtain ⟨_,_,inv,rfl⟩ := receive_iff.mp run
      exact ⟨.resume inv,rfl⟩
  · rintro ⟨init,rfl⟩
    cases init with
    | object => exact .read (.write .done)
    | constant => exact .read .done
    | start call => exact .read (fetch_iff.mpr ⟨_,call,.done⟩)
    | resume inv => exact receive_iff.mpr ⟨_,_,inv,rfl⟩

def observe : Term → Task (Answer V)
  | .input x => .read fun s => fetch (x.eval s) fun v => .done ⟨v,s,[]⟩
  | .project x k => .read fun s => fetch (s.reply x) fun r => .done ⟨r.project k,s,[]⟩
  | .direct n k => receive n (fun r => r.project k)
  | .resultType x => .read fun s => fetch (s.reply x) fun _ =>
      .done ⟨.primitive (.text (GeneratorMethod.units "object")),s,[]⟩
  | .proto x => .read fun s => fetch (s.reply x) fun r =>
      fetch r.object.prototype fun p => .done ⟨.object p,s,[]⟩
  | .root => .read fun s => .done ⟨.object 0,s,[]⟩

theorem observe_iff {e : Term} {a : Answer V} :
    Runs machine (observe e) h a t ↔ Observed h e a ∧ t = a.memory := by
  constructor
  · intro run
    cases e with
    | input =>
      obtain ⟨_,hit,result⟩ := fetch_iff.mp (Runs.read_iff.mp run)
      cases result
      exact ⟨.input hit,rfl⟩
    | project =>
      obtain ⟨r,hit,result⟩ := fetch_iff.mp (Runs.read_iff.mp run)
      cases result
      exact ⟨.project hit (r.read _),rfl⟩
    | direct =>
      obtain ⟨_,r,inv,rfl⟩ := receive_iff.mp run
      exact ⟨.direct inv (r.read _),rfl⟩
    | resultType =>
      obtain ⟨_,hit,result⟩ := fetch_iff.mp (Runs.read_iff.mp run)
      cases result
      exact ⟨.resultType hit,rfl⟩
    | proto =>
      obtain ⟨_,hit,run⟩ := fetch_iff.mp (Runs.read_iff.mp run)
      obtain ⟨_,proto,result⟩ := fetch_iff.mp run
      cases result
      exact ⟨.proto hit proto,rfl⟩
    | root => cases Runs.read_iff.mp run; exact ⟨.root,rfl⟩
  · rintro ⟨seen,rfl⟩
    cases seen with
    | input hit | project hit _ | resultType hit =>
      exact .read (fetch_iff.mpr ⟨_,hit,.done⟩)
    | direct inv _ => exact receive_iff.mpr ⟨_,_,inv,rfl⟩
    | proto hit found =>
      exact .read (fetch_iff.mpr ⟨_,hit,fetch_iff.mpr ⟨_,found,.done⟩⟩)
    | root => exact .read .done

end JsProof.Test262.GeneratorMethodComposition
