import Test262EnumerateGetter
import Test262EnumerateInspect

/-!
A call first evaluates its argument after any explicit counter increment.
The harness catches only an actual TypeError completion. The post-state of
the enumeration feeds all later uses, even through a caught error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Trace := Objects.Enumerate.Trace Context

def before (h : World) : Goal → Option World
  | .throws (some x) => increment h x
  | _ => some h

def prepare (h : World) (q : Query) (g : Goal) : Option (V × World) := do
  let (v,t) ← q.input.eval (← before h g)
  if let .object i := v then guard (visible t i)
  return (v,t)

def observed (h : World) : V → Option (List Key)
  | .object i => (h.node i).map Object.ownKeys
  | _ => none

def report (q : Query) (v : V) (start : World) (trace : Trace) : World :=
  emit trace.heap (.request q.method v (observed start v) (observed trace.heap v)
    trace.result trace.events)

def finish (h : World) : Goal → Objects.Completion ObjectId → Option World
  | .throws _,.typeError => some h
  | .discard,.normal _ => some h
  | .length expected,.normal i => do same h (← length h (.object i)) expected
  | .compare expected,.normal i => compare h (.object i) expected
  | .store x fresh false,.normal i => update h x fresh (.object i)
  | .store x fresh true,.normal i => do
    let (j,t) ← mapKeys h i
    update t x fresh (.object j)
  | _,_ => none

def request (h : World) (q : Query) (g : Goal) : Option World := do
  let (v,t) ← prepare h q g
  let trace ← Objects.Enumerate.run ops t q.method v
  finish (report q v t trace) g trace.result

def Request (h : World) (q : Query) (g : Goal) (finalState : World) : Prop :=
  ∃ v t trace, prepare h q g = some (v,t) ∧
    Objects.Enumerate.Enumerates ops t q.method v trace ∧
    finish (report q v t trace) g trace.result = some finalState

variable {h t : World} {q : Query} {g : Goal}

theorem request_iff : request h q g = some t ↔ Request h q g t := by
  rw [request]
  constructor
  · intro ok
    obtain ⟨⟨v,start⟩,ready,ok⟩ := unpack ok
    obtain ⟨out,ran,finished⟩ := unpack ok
    exact ⟨v,start,out,ready,Objects.Enumerate.run_iff.mp ran,finished⟩
  · rintro ⟨v,start,out,ready,ran,finished⟩
    rw [ready]
    dsimp only [Option.bind,Bind.bind]
    rw [Objects.Enumerate.run_iff.mpr ran]
    exact finished

theorem Request.caught {counter : Option String} (ok : Request h q (.throws counter) t) :
    ∃ v start out, prepare h q (.throws counter) = some (v,start) ∧
      Objects.Enumerate.Enumerates ops start q.method v out ∧
      out.result = .typeError ∧ t = report q v start out := by
  obtain ⟨v,start,out,ready,ran,finished⟩ := ok
  refine ⟨v,start,out,ready,ran,?_⟩
  cases result : out.result <;> rw [result] at finished <;> cases finished
  exact ⟨rfl,rfl⟩

def Goal.expectsThrow : Goal → Bool
  | .throws _ => true
  | _ => false

theorem Request.created (ok : Request h q g t) (ordinary : g.expectsThrow = false) :
    ∃ v start out i, prepare h q g = some (v,start) ∧
      Objects.Enumerate.Enumerates ops start q.method v out ∧
      out.result = .normal i ∧ Objects.Enumerate.ResultArray ops out i ∧
      finish (report q v start out) g (.normal i) = some t := by
  obtain ⟨v,start,out,ready,ran,finished⟩ := ok
  cases result : out.result with
  | normal i =>
    rw [result] at finished
    exact ⟨v,start,out,i,ready,ran,result,ran.array result,finished⟩
  | typeError | throwValue =>
    rw [result] at finished
    cases g with
    | throws _ => cases ordinary
    | store _ _ maps => cases maps <;> cases finished
    | _ => cases finished

def step (h : World) : Command → Option World
  | .bind x input => do
    let (v,t) ← input.eval h
    update t x true v
  | .arrow x => arrow h x
  | .counter x => initCounter h x
  | .tag x y => tag h x y
  | .set x k v => modify h x k v
  | .define x k d => define h x k d
  | .erase x k => erase h x k
  | .request q g => request h q g
  | .same term expected => do same h (← term.eval h) expected
  | .compare name rhs => do compare h (← lookup h name) rhs
end JsProof.Test262.Enumerate
