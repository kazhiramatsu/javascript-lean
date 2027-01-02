import JModelProxyLineageSetup

/-! Retain each internal GetPrototypeOf request, its exact response,
its event contribution, and its successor store. Abrupt requests
terminate the walk at that point. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyHierarchy
open Objects (ObjectId)
open Test262.ProxyPrototype (Action World Event Response called)
open Test262.ProxyPrototype.LinkFlow (Code Finished)
open Test262.ProxyLineage (Prepared Walked prepare Verified)
open Test262.GeneratorMeta (flag)
open Flow.Linear (machine sequence)
open Flow (Runs)
variable {s t : World} {a : Prepared} {i goal n : Nat}
open Test262.ProxyPrototype (ok prepend)
open Test262.ProxyPrototype.LinkFlow (method method_iff)

structure Hop where
  input : World
  base : ObjectId
  answer : Response
  events : List Event
  output : World

def Hop.runs (h : Hop) :=
  Finished (method h.base .get) h.input h.answer h.events h.output

inductive Chain (goal : ObjectId) : Nat → World → ObjectId → Action → List Hop → Prop where
  | abrupt {s i error es t n} : Finished (method i .get) s (.abrupt error) es t →
      Chain goal (n+1) s i (.abrupt error,es,t) [⟨s,i,.abrupt error,es,t⟩]
  | hit {s i es t n} : Finished (method i .get) s (.normal (.object goal)) es t →
      Chain goal (n+1) s i (prepend es (ok t (flag true)))
        [⟨s,i,.normal (.object goal),es,t⟩]
  | stop {s i es t n} : Finished (method i .get) s (.normal (.primitive .null)) es t →
      Chain goal (n+1) s i (prepend es (ok t (flag false)))
        [⟨s,i,.normal (.primitive .null),es,t⟩]
  | more {s i j es t n out tail} : Finished (method i .get) s (.normal (.object j)) es t →
      j ≠ goal → Chain goal n t j out tail →
      Chain goal (n+1) s i (prepend es out) (⟨s,i,.normal (.object j),es,t⟩::tail)

variable {out : Action} {hops : List Hop}

theorem chain : Walked goal n s i out ↔ ∃ hops, Chain goal n s i out hops := by
  constructor
  · intro witness
    induction witness with
    | abrupt hit => exact ⟨_,.abrupt (method_iff.mpr hit)⟩
    | hit hit => exact ⟨_,.hit (method_iff.mpr hit)⟩
    | stop hit => exact ⟨_,.stop (method_iff.mpr hit)⟩
    | more hit other _ ih =>
      obtain ⟨tail,path⟩ := ih
      exact ⟨_,.more (method_iff.mpr hit) other path⟩
  · rintro ⟨steps,witness⟩
    induction witness with
    | abrupt hit => exact .abrupt (method_iff.mp hit)
    | hit hit => exact .hit (method_iff.mp hit)
    | stop hit => exact .stop (method_iff.mp hit)
    | more hit other _ ih => exact .more (method_iff.mp hit) other ih

theorem budget (path : Chain goal n s i out hops) : hops.length ≤ n := by
  induction path with
  | more _ _ _ ih => exact Nat.succ_le_succ ih
  | _ => exact Nat.succ_le_succ (Nat.zero_le _)

def log : List Hop → List Event
  | [] => []
  | h::rest => h.events ++ log rest

theorem events (path : Chain goal n s i out hops) : log hops = out.2.1 := by
  induction path with
  | abrupt => rw [log,log,List.append_nil]
  | hit | stop => rfl
  | more _ _ _ ih => rw [log,ih];rfl

theorem calls (path : Chain goal n s i out hops) (hop : Hop) (member : hop ∈ hops) :
    hop.runs := by
  induction path with
  | abrupt hit | hit hit | stop hit =>
    cases member with
    | head => exact hit
    | tail _ missing => cases missing
  | more hit _ _ ih =>
    cases member with
    | head => exact hit
    | tail _ left => exact ih left

end JsProof.JSCert.Registered.ProxyHierarchy
