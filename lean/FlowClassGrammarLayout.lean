import FlowClassLayout
import Test262ClassGrammarInstall

/-!
Ordinary fields, methods and public generators reuse the class installer.
A private generator joins the correct private slot list after allocation.
Public getters and setters extend the descriptor on the selected target.
A deferred constructor is not executed when the class is installed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar
open Flow (Runs)
open Flow.Effect (Implements)

def accessor (l : Layout) (e : Entry) (getter : Bool) (body : Body) : ProgramStep Layout :=
  let owner := targetId l e
  fetch (fun h => h.node owner) fun o =>
  choose (nameKey e.name) fun k =>
  (.action (fun h => some (allocateCode l.ctor body h)) "allocate accessor" : ProgramStep _).bind
    fun id => choose (descriptor (o.own k) getter id) fun desc =>
      commit (fun h => define h owner e.name desc) l

theorem accessor_iff (l : Layout) (e : Entry) (getter : Bool) (body : Body) :
    Implements machine (accessor l e getter body) (fun h => publicAccessor l h e getter body) := by
  intro h out t
  dsimp only [accessor,fetch,publicAccessor]
  rw [Runs.read_iff]
  cases h.node (targetId l e) with
  | none => exact Implements.blocked _
  | some o =>
    dsimp only [choose,Option.bind_eq_bind,Option.bind_some]
    cases nameKey e.name with
    | none => exact Implements.blocked _
    | some k =>
      dsimp only [choose,Option.bind_some]
      rw [allocate_step]
      cases descriptor (o.own k) getter (allocateCode l.ctor body h).1 with
      | none => exact Implements.blocked _
      | some desc => exact commit_iff _ _

def privateGenerator (l : Layout) (e : Entry) : ProgramStep Layout :=
  (.action (fun h => some (allocateGenerator l.ctor ⟨[],{}⟩ h))
    "allocate private generator" : ProgramStep _).bind fun id =>
  ClassFlow.place l e.isStatic e.name id (some (.method id))

theorem private_generator (l : Layout) (e : Entry) :
    Implements machine (privateGenerator l e) (fun h => hiddenGenerator l h e) := by
  intro h out t
  rw [privateGenerator,allocate_step]
  dsimp only [ClassFlow.place,hiddenGenerator]
  cases mergeSlot e.name (.method (allocateGenerator l.ctor ⟨[],{}⟩ h).1)
      (if e.isStatic then l.perClass else l.perInstance).methods with
  | none => exact Implements.blocked _
  | some => exact Implements.done _

def entry (l : Layout) (e : Entry) : ProgramStep Layout :=
  if e.ctor then .done l
  else match e.form with
    | .field n =>
      add l ⟨e.isStatic,.field ⟨e.name,e.hidden,.value (.literal (literalValue n))⟩⟩
    | .ordinary _ =>
      add l ⟨e.isStatic,.method e.name (if e.hidden then .hidden else .ordinary) {}⟩
    | .generator _ =>
      if e.hidden then privateGenerator l e
      else add l ⟨e.isStatic,.generator e.name ⟨[],{}⟩⟩
    | .getter n =>
      if e.hidden then add l ⟨e.isStatic,.method e.name .getter (resultBody n)⟩
      else accessor l e true (resultBody n)
    | .setter _ =>
      if e.hidden then add l ⟨e.isStatic,.method e.name .setter {}⟩
      else accessor l e false {}
    | .nested _ => .blocked "deferred body outside constructor"

theorem entry_iff (l : Layout) (e : Entry) :
    Implements machine (entry l e) (fun h => Grammar.place l h e) := by
  intro h out t
  dsimp only [entry,Grammar.place]
  cases e.ctor with
  | true => exact Implements.done _
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    cases e.form with
    | field | ordinary => dsimp only; exact add_iff _ _
    | generator =>
      cases e.hidden with
      | false => simp only [Bool.false_eq_true,ite_false]; exact add_iff _ _
      | true => simp only [ite_true]; exact private_generator _ _
    | getter | setter =>
      cases e.hidden with
      | false => simp only [Bool.false_eq_true,ite_false]; exact accessor_iff _ _ _ _
      | true => simp only [ite_true]; exact add_iff _ _
    | nested => exact Implements.blocked _

def installEntries (l : Layout) : List Entry → ProgramStep Layout
  | [] => .done l
  | e :: rest => (entry l e).bind fun next => installEntries next rest

theorem placed_iff {l final : Layout} {h t : Store} {es : List Entry} :
    Runs machine (installEntries l es) h final t ↔ Placed l h es final t := by
  induction es generalizing l h with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons e es ih =>
    rw [installEntries,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,tail⟩
      exact .next ((entry_iff _ e).mp first) (ih.mp tail)
    · intro ok
      cases ok with
      | next first tail => exact ⟨_,_,(entry_iff _ e).mpr first,ih.mpr tail⟩

end JsProof.Test262.Classes.GrammarFlow
