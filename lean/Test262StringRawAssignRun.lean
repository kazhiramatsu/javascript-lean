import Test262StringRawAssignSet

/-! A var initialized to [] is the stable receiver. A write reads
its reference before it allocates the new array or object. Calls
resolve the built-in again, read the current raw property and use
StringRaw.Observed even on a checked abrupt completion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

namespace JsProof.Test262.StringRawAssign
open Objects
open StringScripts (World)
open Objects.StringRaw (rawKey)
open JsProof.Test262.StringRaw (Bag Call Created Observed Selected initial select
  assertion observed selected bag created)
open Values (Datum)

inductive Action where
  | start (name : String)
  | update (name : String) (value : Bag)
  | expect (call : Call) (want : StringCodes.Expected)
  | arity (want : Datum)
  deriving Repr, Lean.ToExpr

abbrev Program := List Action

def step (h : World) : Action → Option World
  | .start x => do
    let (v,t) ← bag h (.array [])
    return StringCalls.remember x v t
  | .update x b => do
    let .object i ← h.extra.read x | none
    let (v,u) ← bag h b
    write u i v
  | .expect c w => assertion h c w
  | .arity want => do
    let u ← select h
    let (.normal (.primitive d),t) ← StringScripts.lookup u 40 Assign.lengthKey | none
    if Harness.same d want then some t else none

inductive Step (h : World) : Action → World → Prop where
  | start : Created h (.array []) v t →
      (StringCalls.remember x v t).extra.read x = some v →
      Step h (.start x) (StringCalls.remember x v t)
  | update : h.extra.read x = some (.object i) → Created h b v u →
      Written u i v t → Step h (.update x b) t
  | expect : Observed h c w t → Step h (.expect c w) t
  | arity : Selected h u →
      Get StringScripts.getter u 40 Assign.lengthKey (.object 40) 3 (.normal (.primitive d),t) →
      Step h (.arity d) t

theorem stepped (ok : step h a = some t) : Step h a t := by
  cases a with
  | start =>
    cases ok
    exact .start (created rfl) (JsProof.Test262.StringRaw.remembered _ _ _)
  | update =>
    obtain ⟨r,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | object =>
      obtain ⟨⟨_,_⟩,init,done⟩ := Assign.bind_some_iff.mp rest
      exact .update read (created init) (written done)
    | _ => cases rest
  | expect => exact .expect (observed ok)
  | arity =>
    obtain ⟨u,fn,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨c,_⟩,length,done⟩ := Assign.bind_some_iff.mp tail
    cases c with
    | normal v =>
      cases v with
      | primitive =>
        dsimp only at done
        split at done
        next same =>
          cases (Harness.same_iff _ _).mp same
          cases done
          exact .arity (selected fn) (StringScripts.lookup_iff.mp length)
        next => cases done
      | _ => cases done
    | _ => cases done

def run (h : World) : Program → Option World
  | [] => some h
  | a :: rest => (step h a).bind (fun t => run t rest)

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Step h a u → Runs u rest t → Runs h (a :: rest) t

theorem ran {as : Program} (ok : run h as = some t) : Runs h as t := by
  induction as generalizing h with
  | nil => cases ok; exact .nil
  | cons a as ih =>
    obtain ⟨_,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih tail)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Runs initial p t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : run initial p with
  | none => rw [check,hit] at ok; cases ok
  | some t => exact ⟨t,ran hit⟩

end JsProof.Test262.StringRawAssign
