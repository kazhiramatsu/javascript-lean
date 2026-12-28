import Test262ResourceRejectRead

/-! Every successful assertion includes a failed async brand test,
a newly rejected promise and all jobs up to the next await resumption.
The source-level trace threads locals and the heap through all calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace JsProof.Test262.ResourceReject
open Objects ResourceStack ResourceBuiltin ResourceBrand ResourceQueue
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

structure Rejection (f : Frame) (x : Receiver) (g : Frame) : Prop where
  facts : let m := f.machine
          let h := (makeFunction false m.heap).2
          let t := (ResourcePromise.fresh 11 h).2
          Reads .async m.heap 2 "TypeError" (.object 20) ∧
          locate {f with machine := {m with heap := t}} = some (.object 6) ∧
          Reads .async t 6 "call" (.object 23) ∧
          ∃ v m' u, receiver f {m with heap := t} x = some (v,m') ∧
            Observed h.extra.store.jobs.fresh m'.heap v u ∧
            g = ⟨{m' with heap := u},f.locals⟩

theorem rejected {f x g} (ok : invoke f x = some g) : Rejection f x g := by
  obtain ⟨_,expected,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,aliasOK,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,m⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,wait,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨load_iff.mp (gate.mp expected),gate.mp aliasOK,load_iff.mp (gate.mp method),
    v,m,u,got,observed wait,rfl⟩

def symbol (f : Frame) : Option Frame := do
  let (v,m) ← ResourceStack.scalar .async f.machine .symbol
  bind f "s" v m

def advance (f : Frame) : ResourceBrand.Op → Option Frame
  | .create dest k b => construct f dest k b
  | .newSymbol => symbol f
  | .normal _ => none
  | .denied x => invoke f x

def evaluate : Frame → List ResourceBrand.Op → Option Frame
  | s,[] => some s
  | s,x::xs => (advance s x).bind (fun t => evaluate t xs)

inductive Trace : Frame → List ResourceBrand.Op → Frame → Prop where
  | done : Trace f [] f
  | symbol : ResourceReject.symbol f = some t → Trace t xs u → Trace f (.newSymbol :: xs) u
  | create : construct f d k arg = some t → Trace t xs u → Trace f (.create d k arg :: xs) u
  | denied : Rejection f x t → Trace t xs u → Trace f (.denied x :: xs) u

theorem traced {f xs g} (ok : evaluate f xs = some g) : Trace f xs g := by
  induction xs generalizing f with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp ok
    cases x with
    | newSymbol => exact .symbol one (ih rest)
    | create d k b => exact .create one (ih rest)
    | normal x => cases one
    | denied x => exact .denied (rejected one) (ih rest)

def check (p : Program) : Bool := ((enter p).bind fun f => evaluate f p.body).isSome

def Verified (p : Program) : Prop :=
  ∃ f g, enter p = some f ∧ Trace f p.body g ∧
    (if p.outside then
      load .async f.machine.heap 2 "disposeAsync" = some (.object 6) ∧
      f.locals = initialLocals p
     else
      load .async f.machine.heap 2 "disposeAsync" = some .undef ∧
      find f.locals "disposeAsync" = some (.object 6))

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨f,init,scope⟩ := locality p
  rw [check,init,Option.bind_some] at ok
  cases done : evaluate f p.body with
  | none => rw [done] at ok; cases ok
  | some g => exact ⟨f,g,init,traced done,scope⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.ResourceReject
