import FlowKeyedConstructionLoop
import FlowKeyedTableBuild
import FlowLinearAsk

/-!
Constructor clients choose the input object, hook table and local
registers. Both clients first read NewTarget.prototype and allocate a
fresh receiver. The continuation observes that receiver and the whole
constructor exit, even when an exception was thrown.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstruction
open Objects Flow.Linear
open Keyed.Constructor (Context Frame Action Origin Reason End)
open Assignment.Closing (Hooks)
open KeyedGate (Trace)
variable {S : Type} {ops : Hooks S} {ctx : Context} {h t : Heap S}
  {i : ObjectId} {p q : Frame} {n : Nat} {out : End S}


open GeneratorMeta (key repack unpack)
open ObjectBox (World)
variable {W A : Type} {s z : W}

def allocate (target : ObjectId) : Code World ObjectId :=
  .read fun h =>
    fetch (ObjectBox.read h target (key "prototype")) fun
      | .object p =>
        let (i,t) := h.allocate (Boxing.blank p)
        .write t (.done i)
      | _ => .blocked "expected collection prototype"

theorem allocate_eq (target : ObjectId) (args : List V) (h : World) :
    effect (allocate target) h = KeyedTable.allocate h args target := by
  rw [allocate,effect,KeyedTable.allocate]
  apply lookup_eq;intro value;cases value <;> rfl

theorem allocated {target : ObjectId} {a b : World} :
    Trace (allocate target) a i b ↔ KeyedTable.Allocated a target i b := by
  rw [Trace,trace_iff,allocate_eq _ [],KeyedTable.allocate_iff]

theorem ask_store (q : Query.Op A) (next : A → Code W Unit) (s : W) :
    store (ask q next) s = (Query.eval q >>= fun a => store (next a) s) := by
  rw [store,ask_eq]
  cases Query.eval q <;> rfl

structure Request (S : Type) where
  world : World
  target : ObjectId
  source : Option ObjectId
  seed : World → Heap S
  context : ObjectId → Context
  operations : Context → Hooks S

def launch (r : Request S) (n : Nat) (next : ObjectId → End S → Code W Unit) : Code W Unit :=
  ask (isolate r.world (allocate r.target)) fun (i,u) =>
    let c := r.context i
    ask (executeAt c (r.operations c) n (.start r.source) (r.seed u)) (next i)

theorem launch_eq (r : Request S) (args : List V) (n : Nat)
    (next : ObjectId → End S → Code W Unit) (s : W) :
    store (launch r n next) s = (do
      let (i,u) ← KeyedTable.allocate r.world args r.target
      let c := r.context i
      let out ← Keyed.Constructor.run c (r.operations c) n (r.seed u) (.start r.source)
      store (next i out) s) := by
  rw [launch,ask_store,Query.run,allocate_eq _ args]
  apply continue_eq;rintro ⟨i,u⟩;dsimp only
  rw [ask_store,executeAt_eq]

variable {r : Request S} {next : ObjectId → End S → Code W Unit}

theorem launch_iff :
    Trace (launch r n next) s () z ↔
      ∃ i u out, KeyedTable.Allocated r.world r.target i u ∧
        Keyed.Constructor.run (r.context i) (r.operations (r.context i)) n
          (r.seed u) (.start r.source) = some out ∧ Trace (next i out) s () z := by
  rw [Trace,store_trace,launch_eq _ []]
  constructor
  · intro yes
    obtain ⟨⟨i,u⟩,made,yes⟩ := unpack yes
    obtain ⟨out,ran,last⟩ := unpack yes
    exact ⟨_,_,_,KeyedTable.allocate_iff.mp made,ran,store_trace.mpr last⟩
  · rintro ⟨_,_,_,made,ran,last⟩
    exact repack (KeyedTable.allocate_iff.mpr made) (repack ran (store_trace.mp last))

theorem launch_sound (yes : Trace (launch r n next) s () z) :
    ∃ i u out, KeyedTable.Allocated r.world r.target i u ∧
      Keyed.Constructor.Runs (r.context i) (r.operations (r.context i))
        (r.seed u) (.start r.source) out ∧ Trace (next i out) s () z := by
  obtain ⟨_,_,_,made,ran,last⟩ := launch_iff.mp yes
  exact ⟨_,_,_,made,Keyed.Constructor.run_sound ran,last⟩

theorem launch_complete {u : World}
    (made : KeyedTable.Allocated r.world r.target i u)
    (ran : Keyed.Constructor.Runs (r.context i) (r.operations (r.context i))
      (r.seed u) (.start r.source) out) (last : Trace (next i out) s () z) (base : Nat) :
    KeyedSet.Enough fun extra => Trace (launch r (base+extra) next) s () z := by
  obtain ⟨k,replay⟩ := ran.complete
  exact ⟨k,fun extra le => launch_iff.mpr ⟨_,_,_,made,
    replay _ (Nat.le_trans le (Nat.le_add_left ..)),last⟩⟩

end JsProof.Test262.KeyedConstruction
