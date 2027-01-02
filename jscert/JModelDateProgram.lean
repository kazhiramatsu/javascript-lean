import JModelDateAllocations

/-!
Read a captured method in its live realm and execute all attempted
calls against arbitrary bodies. The count and heap-size claims refer
to the same final state as the trace.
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

variable {p : DateBrand.Program} {A : Type} {body : Body Q R A}

def program (p : DateBrand.Program) (r : Realm) (seed : SymbolId) (body : Body Q R A) :
    Code Q R Unit :=
  (prepare r p.method.setter).bind fun args =>
    (save r seed p.symbol).bind fun v => many r v args body p.calls

def work (p : DateBrand.Program) : Nat :=
  (if p.method.setter then 2 else 0) + (if p.symbol then 0 else 1) + cost p.calls

def Expected (p : DateBrand.Program) (r : Realm) :=
  IntrinsicType.typeOf r.calls (.object r.fn) = .primitive (.text p.expected)

def Result (p : DateBrand.Program) (w t : Store) :=
  w.extendsHeap t ∧ t.heap.extra = p.count ∧ t.heap.nodes.length = w.heap.nodes.length + work p

theorem prepared_size {b : Bool} (ok : Prepared r w b args t) :
    t.heap.nodes.length = w.heap.nodes.length + (if b then 2 else 0) := by
  cases ok with
  | empty => rfl
  | valueOf f u eq state =>
    cases eq
    cases state
    rw [allocated_length,allocated_length]
    rfl

theorem saved_size {b : Bool} (ok : Saved strict r seed w b v t) :
    t.heap.nodes.length = w.heap.nodes.length + (if b then 0 else 1) := by
  cases ok with
  | symbol => rfl
  | arguments => exact allocated_length _ _

theorem exact_run (strict : Bool) (live : Live r p.method w) (ok : Expected p r)
    (run : Runs sys (program p r seed body) w () t) (count : t.heap.extra = p.count) :
    Executed strict p r seed w := by
  obtain ⟨args,a,init,rest⟩ := Runs.bind_iff.mp run
  obtain ⟨v,b,env,tried⟩ := Runs.bind_iff.mp rest
  obtain ⟨one,available⟩ := ready init
  obtain ⟨two,ref⟩ := bare env
  have before := Dates.World.append one two
  obtain ⟨steps,three⟩ := series (live.preserved before) ref (available.keep two) tried
  exact ⟨args,a,v,b,t,live.captured,setup.mp init,(saved_iff strict).mp env,ok,steps,
    Dates.World.append before three,count⟩

end JsProof.JSCert.Registered.DateGate
