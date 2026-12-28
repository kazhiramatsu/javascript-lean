import Test262LiteralWithBody

/-!
Both source alternatives instantiate an actual object environment. Failure identity distinguishes the handler trap from a getter invocation. The newly allocated literal is still empty at the catch, and the outer object binding has not changed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralWith
open ProxyWith
open Objects (ObjectId)
open GeneratorMeta (V key unpack repack)
inductive Program where
  | proxy | mask
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.receiver : Program → String
  | .proxy => "p"
  | .mask => "obj"

def Program.init : Program → Init
  | .proxy => .proxy false (.literal {}) (.inline (.custom ⟨[],none,.raises⟩))
  | .mask => .literal {field := some ("attr",.value (.primitive .null)),getter := some .raises}

def Program.fault : Program → Fault
  | .proxy => .callback
  | .mask => .getter

def Program.history (i : ObjectId) : Program → List Event
  | .proxy => [.lookup .resolve i "attr",.trap .has i 10 9 (key "attr")]
  | .mask => [.lookup .resolve i "attr",.getter i unscopables]

def setup (p : Program) : Option (ObjectId × World) := do
  let initial : World := {helper := .plain}
  let s ← initial.declare [p.receiver] (some p.init)
  pure (← s.idOf p.receiver,s)

def run (p : Program) : Option World := do
  let (i,s) ← setup p
  let (.normal (),t) ← (catches .testError (literal [i] "attr")).run s | none
  pure t

def Effect (p : Program) (t : World) :=
  ∃ i s u e, setup p = some (i,s) ∧
    (literal [i] "attr").run s = some (.abrupt e,u) ∧
    e.kind = .testError ∧ t = u.emit (.caught e)

theorem run_iff {p t} : run p = some t ↔ Effect p t := by
  constructor
  · intro ok
    obtain ⟨⟨i,s⟩,start,ok⟩ := unpack ok
    obtain ⟨⟨result,u⟩,caught,ok⟩ := unpack ok
    cases result with
    | normal =>
      cases ok
      obtain ⟨why,t,error,kind,endState⟩ := catches_iff.mp caught
      exact ⟨i,s,t,why,start,error,kind,endState⟩
    | abrupt => cases ok
  · rintro ⟨i,s,u,e,start,fault,kind,rfl⟩
    exact repack start (repack (catches_iff.mpr ⟨e,u,fault,kind,rfl⟩) rfl)

theorem only_error {p t} (ok : Effect p t) :
    ∃ i s, setup p = some (i,s) ∧ t.events = p.history i ++ [.caught p.fault] ∧
      t.heap = (s.fresh ProxyCall.dataObject).2.heap ∧ t.vars = s.vars := by
  obtain ⟨i,s,u,e,start,error,_,rfl⟩ := ok
  cases p <;> cases start <;> cases error <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem still_empty {p t} (ok : Effect p t) :
    ∃ i s d, setup p = some (i,s) ∧ s.heap.node d = none ∧
      t.heap.node d = some ProxyCall.dataObject ∧ LiteralMethod.own t.heap d (key "attr") = none := by
  obtain ⟨i,s,start,_,heap,_⟩ := only_error ok
  let d := (s.heap.allocate ProxyCall.dataObject).1
  have node : t.heap.node d = some ProxyCall.dataObject := by rw [heap]; exact s.heap.node_allocate _
  refine ⟨i,s,d,start,s.heap.allocate_fresh _,node,?_⟩
  unfold LiteralMethod.own
  rw [node]
  rfl

theorem proxy_installed {i s} (ok : setup .proxy = some (i,s)) :
    ∃ w, find i s.wrappers = some w ∧ w.target = 9 ∧ w.handler = 10 ∧
      w.off = false ∧ find w.handler s.handlers = some (.custom ⟨[],none,.raises⟩) := by
  cases ok
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem mask_installed {i s} (ok : setup .mask = some (i,s)) :
    ∃ f, LiteralMethod.own s.heap i (key "attr") = some (.fresh (.primitive .null)) ∧
      LiteralMethod.own s.heap i unscopables = some (.accessor (some f) none true true) ∧
      find f s.getters = some ⟨[],.raises⟩ := by
  cases ok
  exact ⟨_,rfl,rfl,rfl⟩

end JsProof.Test262.LiteralWith
