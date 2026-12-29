import Test262AsyncDisposeJobs

/-!
Distinguish a settled disposal promise from a pending one at the
return of the intrinsic. Compare the native reaction queue including
the adoption job and the singular final $DONE() notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

inductive Kind where
  | unwrap | forward | checkError | install | resume | done
  deriving Repr, DecidableEq

def Reaction.kind : Reaction → Kind
  | .unwrap .. => .unwrap
  | .forward .. => .forward
  | .checkError .. => .checkError
  | .install .. => .install
  | .resume .. => .resume
  | .done .. => .done

def Plan.order : Plan → List Kind
  | .absent => []
  | .method .. => [.unwrap,.resume,.done]
  | .getter | .thrown => [.forward,.install,.checkError,.forward,.resume,.done]
  | .rejected => [.unwrap,.install,.forward,.checkError,.forward,.resume,.done]

def Plan.result (p : Plan) (h : World) : Option Async.Outcome :=
  if p.raises then h.extra.reason.map (fun i => .rejected (.object i)) else some success

def settled (p : Plan) (c : Cap) (h : World) : Bool :=
  match p.result h with
  | some out => idle h c out
  | none => false

def awaits (p : Plan) (c : Cap) (h : World) : Bool :=
  match h.extra.tasks.lookup c.promise,h.extra.tasks.queue with
  | some (.pending []),[(.unwrap dst,v)] =>
    decide (dst = c.promise ∧ p.result h = some (project v))
  | _,_ => false

def synchronous (p : Plan) (c : Cap) (h : World) : Bool :=
  let quiet := h.extra.tasks.queue.isEmpty && settled p c h
  decide (native h c.address = some c.promise) &&
  match p with
  | .absent => h.extra.calls.isEmpty && quiet
  | .getter | .thrown => attempted p h && quiet
  | .method .. | .rejected => attempted p h && awaits p c h

def start (p : Plan) : Option (World × Nat × Nat) := do
  let h ← setup p
  guard (method h (if p.raises then shared else p.receiver) = some disposeFn)
  if p.raises then
    let (main,t) := reserve h
    let (assertion,u) := reserve t
    guard (getValue u catchCtor (key "name") = some (str "CatchError"))
    guard (getValue u disposeFn (key "call") = some (.object callId))
    return (u,main,assertion)
  else
    guard (p ≠ .absent)
    return (h,0,0)

def waitFor (p : Plan) (main assertion : Nat) (c : Cap) (h : World) : Option World := do
  let (src,t) ← if p.raises then do
    pure (assertion,← rejects h c assertion)
  else pure (c.promise,h)
  let u ← subscribe t src (.resume main)
  let (unused,v) := reserve u
  subscribe v main (.done unused)

def complete (p : Plan) (want : List V) (main : Nat) (c : Cap) (h : World) :=
  let d := h.extra
  let order := d.deliveries.map fun job => job.1.kind
  settled p c h && idle h ⟨0,main⟩ success && d.tasks.unhandled.isEmpty &&
    decide (d.reports = [[]] ∧ order = p.order ∧ d.assertions = want ∧
      d.approvals = d.reason.toList ∧ d.calls = [(returnFn,.object p.receiver,[])])

def run (p : Plan) (want : List V) : Option World := do
  let (h,main,a) ← start p
  let (c,t) ← launch p h
  guard (synchronous p c t)
  let u ← waitFor p main a c t
  let v ← drain p want 8 u
  guard (complete p want main c v)
  return v

def Ran (p : Plan) (want : List V) (v : World) : Prop :=
  ∃ h main a c t u, start p = some (h,main,a) ∧ Launched p h c t ∧
    synchronous p c t = true ∧ waitFor p main a c t = some u ∧
    Drained p want u v ∧ complete p want main c v = true

theorem ran {p want v} (yes : run p want = some v) : Ran p want v := by
  obtain ⟨⟨h,main,a⟩,prep,more⟩ := unpack yes
  obtain ⟨⟨c,t⟩,beginCall,more⟩ := unpack more
  obtain ⟨_,first,more⟩ := unpack more
  obtain ⟨u,handler,more⟩ := unpack more
  obtain ⟨w,jobs,more⟩ := unpack more
  obtain ⟨_,last,e⟩ := unpack more
  cases e
  exact ⟨_,_,_,_,_,_,prep,launch_iff.mp beginCall,guarded first,handler,
    drained jobs,guarded last⟩

theorem Ran.history {p want v} (done : Ran p want v) :
    v.extra.tasks.queue = [] ∧ v.extra.tasks.unhandled = [] ∧
    v.extra.reports = [[]] ∧ (v.extra.deliveries.map (fun job => job.1.kind)) = p.order ∧
    v.extra.assertions = want ∧ v.extra.approvals = v.extra.reason.toList ∧
    v.extra.calls = [(returnFn,.object p.receiver,[])] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d,ok⟩ := done
  obtain ⟨rest,trace⟩ := Bool.and_eq_true_iff.mp ok
  have quiet := (Bool.and_eq_true_iff.mp rest).2
  exact ⟨d.finished,List.isEmpty_iff.mp quiet,of_decide_eq_true trace⟩

end JsProof.Test262.AsyncDispose
