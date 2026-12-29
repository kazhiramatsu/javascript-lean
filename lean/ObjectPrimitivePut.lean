import ObjectProxySet
import ObjectInvoke
import ObjectCompound
import ObjectPrototypeExotic

/-!
ECMA-262 (2025) §§10.1.9.2 and 10.5.9, for ordinary prefixes terminating in an ordinary lookup, a revoked proxy, or one live proxy with an ordinary target and a set trap. The link map describes the actual object kinds. Every intermediate base is inspected once. This walk is used only with primitive receivers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.PrimitivePut
open Compound (chain Flow chain_iff)
open Proxies (Hooks)
variable {S : Type}

/-- Support trap dispatch or abrupt method lookup at a single live proxy.
Absent methods require a separate proof for the target prototype chain. -/
def trap (ops : Hooks S) (call : Calls S) (h : Heap S) (id handler : ObjectId)
    (k : Key) (value receiver : Value) :=
  match ops.lookup h handler .write with
  | (.normal none,_) => none
  | _ => Proxies.set ops call h id k value receiver

/-- Missing own descriptors forward the original receiver to the next
[[Set]], including when the next object is a proxy. -/
def walk (ops : Hooks S) (call : Calls S) (h : Heap S) (k : Key)
    (value receiver : Value) : Nat → ObjectId → Option (Outcome S Bool)
  | 0,_ => none
  | fuel+1,id =>
    match ops.link h id with
    | .revoked => some (.typeError,h)
    | .live _ handler => trap ops call h id handler k value receiver
    | .ordinary =>
      match h.node id with
      | none => none
      | some o =>
        match o.own k,o.prototype with
        | none,some p => walk ops call h k value receiver fuel p
        | d,_ => writeDescriptor call h k value receiver d

inductive Walk (ops : Hooks S) (call : Calls S) (h : Heap S) (k : Key)
    (value receiver : Value) : Nat → ObjectId → Outcome S Bool → Prop where
  | dead : ops.link h i = .revoked →
      Walk ops call h k value receiver (fuel+1) i (.typeError,h)
  | live : ops.link h i = .live target handler →
      trap ops call h i handler k value receiver = some z →
      Walk ops call h k value receiver (fuel+1) i z
  | own : ops.link h i = .ordinary → h.node i = some o → o.own k = some d →
      writeDescriptor call h k value receiver (some d) = some z →
      Walk ops call h k value receiver (fuel+1) i z
  | absent : ops.link h i = .ordinary → h.node i = some o → o.own k = none →
      o.prototype = none → writeDescriptor call h k value receiver none = some z →
      Walk ops call h k value receiver (fuel+1) i z
  | forward : ops.link h i = .ordinary → h.node i = some o → o.own k = none →
      o.prototype = some p → Walk ops call h k value receiver fuel p z →
      Walk ops call h k value receiver (fuel+1) i z

variable {ops : Hooks S} {call : Calls S} {h : Heap S} {k : Key} {value receiver : Value}
  {id fuel : Nat} {z : Outcome S Bool}

theorem Walk.runs (seen : Walk ops call h k value receiver fuel id z) :
    walk ops call h k value receiver fuel id = some z := by
  induction seen with
  | dead dead => rw [walk,dead]
  | live live ran => rw [walk,live];exact ran
  | own ordinary hit own done =>
    rw [walk,ordinary,hit]
    exact (by simp only [own];exact done)
  | absent ordinary hit miss last done =>
    rw [walk,ordinary,hit]
    exact (by simp only [miss,last];exact done)
  | forward ordinary hit miss next _ ih =>
    rw [walk,ordinary,hit]
    exact (by simp only [miss,next];exact ih)

theorem walk_iff :
    walk ops call h k value receiver fuel id = some z ↔
      Walk ops call h k value receiver fuel id z := by
  refine ⟨?_,Walk.runs⟩
  intro run
  induction fuel generalizing id with
  | zero => cases run
  | succ fuel ih =>
    rw [walk] at run
    cases link : ops.link h id with
    | revoked => rw [link] at run;cases run;exact .dead link
    | live => rw [link] at run;exact .live link run
    | ordinary =>
      rw [link] at run
      cases hit : h.node id with
      | none => rw [hit] at run; cases run
      | some obj =>
        rw [hit] at run
        cases seen : obj.own k with
        | some d =>
          simp only [seen] at run
          exact .own link hit seen run
        | none =>
          cases parent : obj.prototype with
          | none =>
            simp only [seen,parent] at run
            exact .absent link hit seen parent run
          | some j =>
            simp only [seen,parent] at run
            exact .forward link hit seen parent (ih run)

theorem Walk.unique (a : Walk ops call h k value receiver fuel id z)
    (b : Walk ops call h k value receiver fuel id other) : z = other :=
  Option.some.inj (a.runs.symm.trans b.runs)

theorem Walk.increase (a : Walk ops call h k value receiver fuel id z) {more : Nat}
    (enough : fuel ≤ more) : Walk ops call h k value receiver more id z := by
  induction a generalizing more with
  | dead gone =>
    cases more with
    | zero => cases enough
    | succ => exact .dead gone
  | live proxy ran =>
    cases more with
    | zero => cases enough
    | succ => exact .live proxy ran
  | own ordinary hit own ran =>
    cases more with
    | zero => cases enough
    | succ => exact .own ordinary hit own ran
  | absent ordinary hit miss last ran =>
    cases more with
    | zero => cases enough
    | succ => exact .absent ordinary hit miss last ran
  | forward ordinary hit miss next _ ih =>
    cases more with
    | zero => cases enough
    | succ => exact .forward ordinary hit miss next (ih (Nat.le_of_succ_le_succ enough))

end JsProof.Objects.PrimitivePut
