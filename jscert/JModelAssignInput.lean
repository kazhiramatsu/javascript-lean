import JModelAssignEntry

/-! Roll out the allocation and descriptor updates contributed by each
argument. An array can supply a source here, but the ordinary target
path must refuse it before collecting any further arguments. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Atom Primary Input Entry defineFresh secure plain)

def add (id : ObjectId) (entry : Entry) : Code V :=
  (field entry).bind fun (k,d) =>
    .read fun h =>
      fetch (h.node id) fun o =>
        insist (plain h id && o.extensible && (o.own k).isNone)
          (.write (h.setNode id (o.put k d)) (.done (.object id)))

theorem add_effect (id x h) : effect (add id x) h =
    (defineFresh h id x).map (fun t => (Objects.Value.object id,t)) := by
  rw [add,sequence,field_effect,defineFresh]
  cases Entry.eval h x with
  | none => rfl
  | some p =>
    obtain ⟨k,d,t⟩ := p
    dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, pair, effect]
    cases t.node id with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_some]
      cases (plain t id && o.extensible && (o.own k).isNone) <;> rfl

def primary : Primary → Code V
  | .atom a => atom a
  | .object entry => .read fun h =>
    let (id,t) := h.allocate {}
    .write t (match entry with | none => .done (.object id) | some x => add id x)
  | .singleton a => (atom a).bind fun v =>
    .read fun h =>
      let (id,t) := h.allocate {properties := [
        (Objects.Assign.indexKey 0,.fresh v),
        (Objects.Assign.lengthKey,.data (.primitive (.number (Values.Number.ofNat 1))) true false false)]}
      .write t <| .read fun u =>
        .write {u with extra := {u.extra with arrays := id::u.extra.arrays}} (.done (.object id))

theorem primary_effect (x h) : effect (primary x) h = Primary.eval h x := by
  cases x with
  | atom a => exact atom_effect a h
  | object entry =>
    cases entry with
    | none => rfl
    | some entry =>
      rw [primary,effect,effect,add_effect,Primary.eval]
      cases h.allocate {} with
      | mk i t => dsimp only; cases defineFresh t i entry <;> rfl
  | singleton a =>
    rw [primary,sequence,atom_effect,Primary.eval]
    cases Atom.eval h a <;> rfl

def input : Input → Code V
  | .base p => primary p
  | .define p x => (primary p).bind fun
    | .object id => add id x
    | _ => .blocked "definition requires object"
  | .restrict mode p => (primary p).bind fun
    | .object id => .read fun h =>
      insist (plain h id) <| fetch (h.node id) fun o =>
        .write (h.setNode id (secure mode o)) (.done (.object id))
    | _ => .blocked "restriction requires object"

theorem input_effect (x h) : effect (input x) h = Input.eval h x := by
  cases x with
  | base p => exact primary_effect p h
  | define p entry =>
    rw [input,sequence,primary_effect,Input.eval]
    cases Primary.eval h p with
    | none => rfl
    | some q =>
      obtain ⟨v,t⟩ := q
      cases v with
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [add_effect]
        cases defineFresh t i entry <;> rfl
      | _ => rfl
  | restrict mode p =>
    rw [input,sequence,primary_effect,Input.eval]
    cases Primary.eval h p with
    | none => rfl
    | some q =>
      obtain ⟨v,t⟩ := q
      cases v with
      | object i =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
        cases plain t i <;> cases t.node i <;> rfl
      | _ => rfl

end JsProof.JSCert.Registered.AssignVM
