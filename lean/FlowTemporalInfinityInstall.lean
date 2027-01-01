import Test262TemporalInfinity
import FlowTemporalWorld

/-!
Install two distinct accessor functions and then the holder object.
The prototype check uses the post-installation world, exactly as the
original Installed predicate does. No postulated observer is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open NumberHook (Base Installed getters configure install observer)
variable {q : Hook}

def checkBase (q : Hook) : Code S Unit :=
  .read fun w =>
    match w.heap.node q.proto with
    | none => .blocked "numeric observer prototype is missing"
    | some parent => ensure (parent.prototype.isNone && (parent.own (.symbol q.symbol)).isNone)

theorem base_iff : Runs sys (checkBase q) w () t ↔ Base w q.proto q.symbol ∧ w = t := by
  rw [checkBase,Runs.read_iff]
  cases node : w.heap.node q.proto with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,hit,_⟩,_⟩; rw [node] at hit; cases hit
  | some parent =>
    rw [ensure_iff,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isNone_iff_eq_none]
    constructor
    · exact fun h => ⟨⟨_,node,h.1⟩,h.2⟩
    · rintro ⟨⟨_,hit,ok⟩,eq⟩
      cases Option.some.inj (node.symm.trans hit)
      exact ⟨ok,eq⟩

def push (o : Object) : Code S Unit := .read fun w => .write (w.push o none) (.done ())

theorem pushed {o : Object} : Runs sys (push o) w () t ↔ t = w.push o none := by
  rw [push,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]
  exact eq_comm

def attach (q : Hook) : Code S Unit :=
  seq (push {}) (seq (push {}) (seq (push (observer q)) (checkBase q)))

theorem attach_iff : Runs sys (attach q) w () t ↔ t = install w q ∧ Base t q.proto q.symbol := by
  rw [attach,seq_iff]
  constructor
  · rintro ⟨_,first,tail⟩
    obtain ⟨_,second,tail⟩ := seq_iff.mp tail
    obtain ⟨_,third,after⟩ := seq_iff.mp tail
    obtain ⟨ready,rfl⟩ := base_iff.mp after
    rw [pushed.mp third,pushed.mp second,pushed.mp first] at ready ⊢
    exact ⟨rfl,ready⟩
  · rintro ⟨rfl,ready⟩
    exact ⟨_,pushed.mpr rfl,seq_iff.mpr ⟨_,pushed.mpr rfl,seq_iff.mpr
      ⟨_,pushed.mpr rfl,base_iff.mpr ⟨ready,rfl⟩⟩⟩⟩

theorem installed_iff (ids : q = configure w q.proto q.symbol q.label q.result) :
    Runs sys (attach q) w () t ↔ Installed q w t := by
  rw [attach_iff]
  constructor
  · rintro ⟨rfl,base⟩
    obtain ⟨_,g,_,wg⟩ := World.push_state w {} none
    obtain ⟨no,h,_,gh⟩ := World.push_state (w.push {} none) {} none
    obtain ⟨_,node,blank,ht⟩ := World.push_state (getters w) (observer q) none
    have gt := World.append gh ht
    have distinct : w.heap.nodes.length ≠ (w.push {} none).heap.nodes.length := by
      intro eq
      rw [← eq,g] at no
      cases no
    have getter : q.getter = w.heap.nodes.length := congrArg Hook.getter ids
    have alt : q.fallback = (w.push {} none).heap.nodes.length := congrArg Hook.fallback ids
    have obj : q.receiver = (getters w).heap.nodes.length := congrArg Hook.receiver ids
    exact ⟨ids,rfl,getter.symm ▸ (gt.2 _ _ g).1,alt.symm ▸ (ht.2 _ _ h).1,
      by rw [getter,alt]; exact distinct,⟨by rw [obj]; exact node,base⟩,
      by rw [obj]; exact blank,World.append wg gt⟩
  · exact fun h => ⟨h.setup,h.read.base⟩

end JsProof.Test262.TemporalInfinityComposition
