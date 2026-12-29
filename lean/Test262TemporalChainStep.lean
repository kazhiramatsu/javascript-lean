import Test262TemporalChainRead

/-!
Each date method receives one argument, a new ordinary object.
Each successful result is a fresh branded object, observed via its own
slots. Getter arguments in a helper call refer back to the unmodified
date constructed at the beginning of that iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

def run (p : Params) (initial : View) (v : DateValue) : List Assertion → Bool
  | [] => true
  | a :: rest =>
    match Civil.change v p.system p.kind a.edit.input with
    | some (.normal out) =>
      (a.expected initial).ok p out && run p initial out rest
    | _ => false

def checkRow (p : Params) (xs : List Assertion) (f : Fields) :=
  match createDate p.system p.kind f with
  | none => false
  | some v =>
    let view := v.read p.system p.kind
    view.era.isSome && run p view v xs

def check (prog : Program) :=
  checkRow prog.params prog.changes prog.first &&
    match prog.other with
    | some f => checkRow prog.params prog.changes f
    | none => true

structure Applied (r : Host) (p : Params) (a : Assertion) (id : ObjectId) (v : DateValue)
    (w : World S) (store : Calendars) (j : ObjectId) (out : DateValue) (t : World S) : Prop where
  receiver : At r p v w store id
  lookup : ∀ call, Get call w.heap id (key "with") (.object id) 2 (.normal (.object r.fn),w.heap)
  invoke : ∃ i u, Prepared r.base w (property a.edit.input) i u ∧
    (∀ next : ObjectId → List V → Heap S → Option (Outcome S Unit),
      enter u.slots (.require p.kind.family) (.object id) [.object i] u.heap next =
        next id [.object i] u.heap) ∧
    u.create r.prototype (out.payload p.kind) = some (j,t) ∧
    World.Created u r.prototype (out.payload p.kind) j t
  updated : Changed v p.system p.kind a.edit.input (.normal out)
  different : id ≠ j
  fresh : At r p out t (put store j p.system) j
  kept : Extension w store t (put store j p.system)

variable {S : Type} {w : World S} {p : Params} {r : Host} {store : Calendars}
  {id opt : ObjectId} {a : Assertion} {v out : DateValue} {initial : View}

theorem applied (live : Live r p w) (receiver : At r p v w store id)
    (answer : Civil.change v p.system p.kind a.edit.input = some (.normal out))
    (read : (a.expected initial).ok p out) :
    ∃ j t, Applied r p a id v w store j out t ∧ Observed (a.expected initial) p out := by
  have changed := Civil.changed answer
  cases changed with
  | returned supplied complete built =>
    obtain ⟨i,u,args⟩ := TemporalMerge.prepare live.clean (property a.edit.input)
    obtain ⟨j,t,made,new⟩ := World.created u r.prototype built.projection.valid
    have active := receiver.keep args.kept
    have keep := grow new.2.2.2.2.2.2 store p.system new.2.1
    exact ⟨j,t,⟨receiver,receiver.method live,⟨i,u,args,active.enter _,made,new⟩,
      .returned supplied complete built,active.fresh new.2.1,allocated r store built new,
      (same args.kept store).trans keep⟩,TemporalMerge.observed built read⟩

end JsProof.Test262.TemporalChain
