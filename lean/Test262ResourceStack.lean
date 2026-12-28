import Test262ResourceRead
import Test262ResourceEvaluate

/-! Exact source binding and the per-statement proof for a stack
Script. Declaration and assignment are checked in each Script mode.
Every accepted prefix contributes a heap transition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceStack
open Objects
open GeneratorMeta (V key)

def Checked (k : Family) (strict : Bool) (m : Machine) (c : Command) (u : Machine) : Prop :=
  match c with
  | .bind name expr => ∃ v t, evaluate k m expr = some (v,t) ∧
      GlobalVar.Placed 2 (calls k) strict t.heap (key name) v u.heap ∧ u.nextSymbol = t.nextSymbol
  | .discard x op => ∃ v, Called k m x op (.ok v,u)
  | .same expr rhs => ∃ v t, evaluate k m expr = some (v,t) ∧ expected k t rhs = some (v,u)
  | .throws x op err =>
    let ctorId := (exception err).2.1
    let h := (makeFunction false m.heap).2
    ∃ actual t e,
      Reads k m.heap 2 (exception err).1 (.object ctorId) ∧
      Called k {m with heap := h} x op (.error (.builtin actual),t) ∧
      ResourcePromise.makeError (exception actual).2.2 t.heap = (e,u.heap) ∧
      t.heap.node e = none ∧ u.heap.extra.errorData e = true ∧
      Reads k u.heap e "constructor" (.object ctorId)
  | .distinct x y => u = m ∧ ∃ i j, Reads k m.heap 2 x (.object i) ∧
      Reads k m.heap 2 y (.object j) ∧ i ≠ j
  | .instance x => u = m ∧ ∃ i o, Reads k m.heap 2 x (.object i) ∧
      m.heap.node i = some o ∧ Prototypes.leads m.heap o.prototype 4

theorem checked {k m c u} (ok : execute k m c = some u) (strict : Bool) :
    Checked k strict m c u := by
  cases c with
  | bind name expr =>
    obtain ⟨⟨v,t⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,set,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨v,t,one,GlobalVar.placed _ set strict,rfl⟩
  | discard x op =>
    rw [execute] at ok
    cases valid : success k m x op with
    | none => rw [valid] at ok; cases ok
    | some p =>
      obtain ⟨v,t⟩ := p
      rw [valid] at ok
      cases ok
      obtain ⟨⟨answer,u⟩,got,last⟩ := Assign.bind_some_iff.mp valid
      cases answer <;> cases last
      exact ⟨v,call_iff.mp got⟩
  | same => exact same_step.mp ok
  | throws => exact checked_error ok
  | distinct x y =>
    obtain ⟨i,a,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,b,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,different,done⟩ := Assign.bind_some_iff.mp last
    cases done
    exact ⟨rfl,i,j,ref_iff.mp a,ref_iff.mp b,gate.mp different⟩
  | «instance» x =>
    obtain ⟨_,chain,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨rfl,instance_chain (gate.mp chain)⟩

def run (k : Family) : Machine → List Command → Option Machine
  | m,[] => some m
  | m,c :: rest => (execute k m c).bind (fun t => run k t rest)

inductive Sequence (k : Family) (strict : Bool) : Machine → List Command → Machine → Prop where
  | nil : Sequence k strict m [] m
  | cons : execute k m c = some t → Checked k strict m c t →
      Sequence k strict t tail u → Sequence k strict m (c :: tail) u

theorem run_iff {k m cs u} (strict : Bool) :
    run k m cs = some u ↔ Sequence k strict m cs u := by
  constructor
  · induction cs generalizing m with
    | nil => intro ok; cases ok; exact .nil
    | cons c cs ih =>
      intro ok
      obtain ⟨t,step,more⟩ := Assign.bind_some_iff.mp ok
      exact .cons step (checked step strict) (ih more)
  · intro seq
    induction seq with
    | nil => rfl
    | cons step _ _ ih => rw [run,step]; exact ih

def check (p : Program) : Bool :=
  ((start p).bind (fun m => run p.family m p.body)).isSome

def Verified (strict : Bool) (p : Program) :=
  ∃ m u, start p = some m ∧ Started strict p m ∧ Sequence p.family strict m p.body u

theorem verified {p : Program} (strict : Bool) : check p = true ↔ Verified strict p := by
  constructor
  · intro ok
    unfold check at ok
    cases done : (start p).bind (fun m => run p.family m p.body) with
    | none => rw [done] at ok; cases ok
    | some u =>
      obtain ⟨m,first,steps⟩ := Assign.bind_some_iff.mp done
      exact ⟨m,u,first,started first strict,(run_iff strict).mp steps⟩
  · rintro ⟨m,u,first,_,steps⟩
    rw [check,first,Option.bind_some,(run_iff strict).mpr steps]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,(verified strict).mp ok⟩

end JsProof.Test262.ResourceStack
