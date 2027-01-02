import JModelDateGate
import FlowLaws

/-!
Setters allocate a valueOf closure and then the object referring to it.
The optional symbol or arguments object is installed after the argument
list. The proof identifies the exact heap after each allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateGate
open Test262 Test262.DateBrand
open Objects Objects.Dates
open DateRealm (Realm Live)
open GeneratorMeta (V key str)
open Flow (Plan Runs System)

variable {Q R : Type} {sys : System Store Q R}
  {w t : Store} {r : Realm} {m : Method} {v : V}
  {strict : Bool} {seed : SymbolId} {args : List V}

variable {b : Bool}

def fresh (o : Object) : Code Q R ObjectId :=
  .read fun w => .write (w.push o none) (.done w.heap.nodes.length)

theorem fresh_iff {o : Object} {i : ObjectId} :
    Runs sys (fresh o) w i t ↔ w.heap.nodes.length = i ∧ w.push o none = t := by
  rw [fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff]

def prepare (r : Realm) : Bool → Code Q R (List V)
  | false => .done []
  | true =>
    (fresh (closure r)).bind fun f => (fresh (argument r f)).bind fun i => .done [.object i]

theorem setup : Runs sys (prepare r b) w args t ↔ Prepared r w b args t := by
  constructor
  · intro run
    cases b with
    | false =>
      cases run
      exact .empty
    | true =>
      obtain ⟨_,_,a,b⟩ := Runs.bind_iff.mp run
      obtain ⟨rfl,rfl⟩ := fresh_iff.mp a
      obtain ⟨_,_,c,d⟩ := Runs.bind_iff.mp b
      obtain ⟨rfl,rfl⟩ := fresh_iff.mp c
      cases d
      exact .valueOf _ _ rfl rfl
  · intro ran
    cases ran with
    | empty => exact .done
    | valueOf f u eq state =>
      cases eq
      cases state
      exact Runs.bind_iff.mpr ⟨_,_,.read (.write .done),
        Runs.bind_iff.mpr ⟨_,_,.read (.write .done),.done⟩⟩

def save (r : Realm) (seed : SymbolId) : Bool → Code Q R V
  | true => .done (.symbol seed)
  | false => (fresh (ArrayCallback.argumentRecord r.objectProto [])).bind fun i => .done (.object i)

theorem saved_iff (strict : Bool) :
    Runs sys (save r seed b) w v t ↔ Saved strict r seed w b v t := by
  constructor
  · intro run
    cases b with
    | true =>
      cases run
      exact .symbol
    | false =>
      obtain ⟨_,_,a,b⟩ := Runs.bind_iff.mp run
      obtain ⟨rfl,rfl⟩ := fresh_iff.mp a
      cases b
      exact .arguments
  · intro ok
    cases ok with
    | symbol => exact .done
    | arguments => exact Runs.bind_iff.mpr ⟨_,_,.read (.write .done),.done⟩

theorem ready (run : Runs sys (prepare r b) w args t) :
    w.extendsHeap t ∧ Available r b t args := by
  obtain ⟨_,_,proof,kept,ok⟩ := DateBrand.prepared r w b
  obtain ⟨rfl,rfl⟩ := Runs.deterministic run (setup.mpr proof)
  exact ⟨kept,ok⟩

theorem bare (run : Runs sys (save r seed b) w v t) : w.extendsHeap t ∧ Bare t v := by
  obtain ⟨_,_,proof,kept,ok⟩ := DateBrand.saved false r seed w b
  obtain ⟨rfl,rfl⟩ := Runs.deterministic run ((saved_iff false).mpr proof)
  exact ⟨kept,ok⟩

end JsProof.JSCert.Registered.DateGate
