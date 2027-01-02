import JModelClockInput

/-!
A date allocation appends one node and sets one internal slot. Its
fresh identifier is forced by the old missing node and new live node.
Reusing the result in later statements preserves every older slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ClockRead
open Test262 Test262.DateGetter
open Objects Objects.Dates
open DateRealm (Live Holds Created Resolved)
open GeneratorMeta (V key ascii unpack repack)
open Flow (Plan Runs System)
variable {S : Type} {r : DateRealm.Realm} {m base : Method} {i : ObjectId}
  {w t u : World S} {e out : Epoch} {clock : Clock} {env : DateExpr.Env}
  {k : Nat} {now : Int} {q : DateGetter.Row} {xs ys rows : List DateGetter.Row}

variable {Q R : Type} {sys : System (World S) Q R}

theorem only_new {h : Heap S} {o a : Object} (old : h.node i = none)
    (fresh : (h.allocate o).2.node i = some a) : i = h.nodes.length := by
  suffices ∀ (ns : List Object) (j : Nat), ({h with nodes := ns} : Heap S).node j = none →
      ({h with nodes := ns ++ [o]} : Heap S).node j = some a → j = ns.length from this h.nodes i old fresh
  intro ns
  induction ns with
  | nil =>
    intro j _ new
    cases j with
    | zero => rfl
    | succ k => cases new
  | cons x ns ih =>
    intro j missing new
    cases j with
    | zero => cases missing
    | succ j => exact congrArg Nat.succ (ih j missing new)

theorem identity (built : Created r w e i t) : i = w.heap.nodes.length := by
  have node := built.holds.node
  rw [built.alloc] at node
  exact only_new (o := DateRealm.plain r) built.fresh node

theorem grow (w : World S) (o : Object) (v : Option Epoch) :
    (w.push o v).heap.nodes.length = w.heap.nodes.length + 1 := by
  change (w.heap.nodes ++ [o]).length = _
  rw [List.length_append]
  rfl

def allocate (r : DateRealm.Realm) (e : Epoch) : Plan (World S) Q R ObjectId :=
  .read fun s => .write (s.push (DateRealm.plain r) (some e)) (.done s.heap.nodes.length)

theorem allocated (pre : Live r base w) (valid : e.Valid) :
    Runs sys (allocate r e) w i t ↔ Created r w e i t := by
  rw [allocate,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨fresh,node,slot,ext⟩ := World.pushed w (DateRealm.plain r) (some e)
    exact ⟨pre.instantiable,IntrinsicOwn.HasSlot.read pre.ctor,fresh,rfl,⟨node,slot,valid⟩,ext⟩
  · intro ok
    exact ⟨(identity ok).symm,ok.alloc.symm⟩

def constructRow (env : DateExpr.Env) (now : Int) (r : DateRealm.Realm)
    (q : DateGetter.Row) : Plan (World S) Q R ObjectId :=
  match Argument.eval env now q.arg with
  | none => .blocked "unsupported date argument"
  | some x => match x.eval with
    | none => .blocked "unsupported date construction"
    | some e => allocate r e

theorem created (pre : Live r base w) :
    Runs sys (constructRow env now r q) w i t ↔
      ∃ x e, Arguments env now q.arg x ∧ Construct x e ∧ Created r w e i t := by
  constructor
  · intro ran
    rw [constructRow] at ran
    cases hit : Argument.eval env now q.arg with
    | none => rw [hit] at ran; cases ran
    | some x =>
      rw [hit] at ran
      dsimp only at ran
      cases built : x.eval with
      | none => rw [built] at ran; cases ran
      | some e =>
        rw [built] at ran
        exact ⟨x,e,input.mp hit,construct_iff.mp built,(allocated pre (construct built).2).mp ran⟩
  · rintro ⟨x,e,arg,build,made⟩
    rw [constructRow,input.mpr arg]
    dsimp only
    rw [construct_iff.mpr build]
    exact (allocated pre made.holds.valid).mpr made

end JsProof.JSCert.Registered.ClockRead
