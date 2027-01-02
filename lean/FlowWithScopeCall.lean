import FlowWithScopeAssign

/-!
Function entry creates a fresh receiver for construction and a
separate frame for hoisted variables. Ordinary calls via an object
environment use its object as the receiver. Catch bindings and
declarative scopes take the global receiver in this sloppy profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

def activate (k : Stack) (dest : Option Reference) (fn base : ObjectId) (ctor : Bool) : Task :=
  query (fun s => ProxyWith.find fn s.functions) fun f =>
    .read fun s =>
      let (receiver,t) := if ctor then s.fresh {role := .ordinary} else (base,s)
      let (id,u) := t.fresh {role := .localVars, cells := Cells.reserve [] f.body.vars}
      let frame := Frame.call dest (if ctor then some receiver else none)
      .write (u.event (.invoke fn receiver ctor))
        (enterStmt (frame::k) ⟨id::f.scopes,receiver⟩ f.body)

theorem activate_eq (dest : Option Reference) (fn base : ObjectId) (ctor : Bool) :
    outcome (activate k dest fn base ctor) s = WithScope.activate s k dest fn base ctor := by
  rw [activate,query_eq,WithScope.activate]
  cases ProxyWith.find fn s.functions <;> rfl

def atOwner (k : Stack) (dest : Option Reference) (x : String) (ctor : Bool)
    (ref : Reference) : Task :=
  fetch ref.owner fun i =>
    query (fun s => s.field i x) fun
      | .object fn =>
        query (fun s => s.record i) fun r =>
          activate k dest fn (if r.role = .ordinary then i else 0) ctor
      | _ => .blocked "call target is not an object"

theorem owner_eq (dest : Option Reference) (x : String) (ctor : Bool) (ref : Reference) :
    outcome (atOwner k dest x ctor ref) s = (do
      let .object id ← s.field (← ref.owner) x | none
      WithScope.activate s k dest id (← WithScope.receiver s ref) ctor) := by
  rcases ref with ⟨name,_|i⟩
  · rfl
  change outcome (query (fun s => s.field i x) _) s = _
  rw [query_eq,WithScope.receiver]
  simp only [Option.bind_eq_bind,Option.bind_some]
  cases s.field i x with
  | none => rfl
  | some v =>
    cases v with
    | object fn =>
      simp only [Option.bind_some]
      rw [query_eq]
      cases s.record i with
      | none => rfl
      | some => exact activate_eq _ _ _ _
    | _ => rfl

def call (k : Stack) (ctx : Context) (dest : Sink) (ctor : Bool) (x : String) : Task :=
  sink ctx (fun ref => resolve x (atOwner k ref x ctor) ctx.scopes) dest

theorem call_eq (dest : Sink) (ctor : Bool) (x : String) :
    outcome (call k ctx dest ctor x) s = namedCall s k ctx dest ctor x := by
  rw [call,sink_eq,namedCall]
  cases s.target ctx dest with
  | none => rfl
  | some ref =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [resolve_eq]
    cases s.resolve x ctx.scopes with
    | none => rfl
    | some => exact owner_eq _ _ _ _

end JsProof.Test262.WithScopeComposition
