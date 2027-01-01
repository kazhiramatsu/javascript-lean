import FlowArgumentCallsState

/-! Receiver selection precedes argument evaluation. A trailing save
    reads the member again after the call. The frame only writes its
    counter and queue, so the method store is unchanged at that read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open ArgumentCalls (readObject owner)
open AsyncDelegate (prototypeKey methodKey brand)

structure Target where
  id : Nat
  base : Option Nat
  later : Option (Classes.Store × Nat)

def prepare : Form → Code (Classes.Store × Nat)
  | .classMethod _ stat hidden =>
    (fetch (ArgumentCalls.methodStore stat hidden)).bind fun h =>
      (fetch (if hidden || stat then some (brand stat) else readObject h 0 prototypeKey)).bind
        fun id => .done (h,id)
  | f => fetch (owner f)

def find (form : Form) : Route → Option Target
  | .direct =>
    match form with
    | .declaration | .expression _ => some ⟨3,none,none⟩
    | _ => none
  | route => do
    let (h,id) ← owner form
    let f ← readObject h id methodKey
    return ⟨f,if route == .extract then none else some id,
      if route == .memberThenSave then some (h,id) else none⟩

def lookup (form : Form) : Route → Code Target
  | .direct => fetch (find form .direct)
  | route =>
    (prepare form).bind fun pair =>
      (fetch (readObject pair.1 pair.2 methodKey)).bind fun f =>
        .done ⟨f,if route == .extract then none else some pair.2,
          if route == .memberThenSave then some pair else none⟩

def save (t : Target) : Option Selected :=
  match t.later with
  | none => some ⟨t.id,t.base,none⟩
  | some (h,id) => do return ⟨t.id,t.base,some (← readObject h id methodKey)⟩

def finish (t : Target) : Code Selected :=
  match t.later with
  | none => .done ⟨t.id,t.base,none⟩
  | some (h,id) =>
    (fetch (readObject h id methodKey)).bind fun f => .done ⟨t.id,t.base,some f⟩

theorem prepare_exact (f : Form) : Read (prepare f) (owner f) := by
  cases f with
  | classMethod _ stat hidden =>
    rw [prepare,owner]
    apply Read.bind (Read.fetch _)
    intro h
    cases (hidden || stat) <;> apply Read.bind (Read.fetch _) <;> exact fun _ => Read.done
  | _ => dsimp only [prepare]; exact Read.fetch _

theorem lookup_exact (f : Form) (r : Route) : Read (lookup f r) (find f r) := by
  cases r with
  | direct => exact Read.fetch _
  | _ =>
    dsimp only [lookup,find]
    apply Read.bind (prepare_exact _)
    rintro ⟨h,i⟩
    apply Read.bind (Read.fetch _)
    exact fun _ => Read.done

theorem finish_exact (t : Target) : Read (finish t) (save t) := by
  unfold finish save
  cases t.later with
  | none => exact Read.done
  | some pair =>
    obtain ⟨h,id⟩ := pair
    apply Read.bind (Read.fetch _)
    exact fun _ => Read.done

theorem lookup_then_save (f : Form) (r : Route) :
    (find f r >>= save) = ArgumentCalls.select f r := by
  cases r with
  | direct => cases f <;> rfl
  | _ =>
    dsimp only [find,ArgumentCalls.select]
    cases owner f with
    | none => rfl
    | some pair =>
      obtain ⟨h,id⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      cases found : readObject h id methodKey <;> first
        | rfl
        | dsimp only [Pure.pure,save]
          rw [ite_eq_left (show (Route.memberThenSave == Route.memberThenSave) = true from rfl)]
          dsimp only
          rw [found]
          rfl

theorem selected_iff {f : Form} {r : Route} {picked : Selected} :
    ArgumentCalls.select f r = some picked ↔
      ∃ t, find f r = some t ∧ save t = some picked := by
  rw [← lookup_then_save]
  exact Objects.Assign.bind_some_iff

end JsProof.Test262.ArgumentCallsComposition
