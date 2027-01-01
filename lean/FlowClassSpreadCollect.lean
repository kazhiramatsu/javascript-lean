import FlowClassSpreadAccess

/-! The iterator is acquired once. The retained NextMethod drives each
    move, including the final observation. A finite prefix survives a
    later abrupt exit. Fuel exhaustion has no terminating trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Iteration
open JsProof.Spread (Ops Receipt Record Access End Start Move)
open Linear (Code emit effect machine runs_iff sequence emit_effect)

variable {S E M I R A : Type}

def collect (ops : Ops S E M I R A) (r : Record I M) : Nat → Code S (End E × List A)
  | 0 => .blocked "iteration budget exhausted"
  | fuel+1 =>
    (nextValue ops r).bind fun
      | .error status => .done (status,[])
      | .ok x =>
        (collect ops r fuel).bind fun tail =>
          .done (tail.1,x::tail.2)

def spread (ops : Ops S E M I R A) (fuel : Nat) : Code S (End E × List A) :=
  (opening ops).bind fun
    | .error status => .done (status,[])
    | .ok r => collect ops r fuel

def pack (out : Receipt S E A) := ((out.exit,out.items),out.state)

theorem pack_iff {out : Receipt S E A} {ran : Option (Receipt S E A)} :
    ran.map pack = some (pack out) ↔ ran = some out := by
  constructor
  · intro eq
    cases ran with
    | none => cases eq
    | some r =>
      cases r
      cases out
      cases eq
      rfl
  · rintro rfl; rfl

theorem collect_effect (ops : Ops S E M I R A) (r : Record I M) (s : S) (fuel : Nat) :
    effect (collect ops r fuel) s = (Spread.collect ops r s fuel).map pack := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [collect,sequence,next_effect,Spread.collect]
    cases Spread.stepValue ops r s with
    | stop => rfl
    | item x t =>
      simp only [moved,Option.bind_eq_bind,Option.bind_some,sequence,ih]
      cases Spread.collect ops r t fuel <;> rfl

theorem spread_effect (ops : Ops S E M I R A) (s : S) (fuel : Nat) :
    effect (spread ops fuel) s = (Spread.expand ops s fuel).map pack := by
  rw [spread,sequence,opening_effect,Spread.expand]
  cases Spread.acquire ops s with
  | failed => rfl
  | ready r t => exact collect_effect ops r t fuel

variable {ops : Ops S E M I R A} {r : Record I M} {s : S}
  {out : Receipt S E A} {fuel : Nat}

theorem collect_iff :
    Runs machine (collect ops r fuel) s (out.exit,out.items) out.state ↔
    Spread.Visits ops r s out ∧ out.items.length < fuel := by
  rw [runs_iff,collect_effect]
  exact pack_iff.trans Spread.collect_iff

def Execution (ops : Ops S E M I R A) (s : S) (fuel : Nat) (out : Receipt S E A) :=
  VM.Trace Linear.expansion (VM.start (spread ops fuel) s)
    (VM.start (.done (out.exit,out.items)) out.state)

theorem execution_iff :
    Execution ops s fuel out ↔ Spread.expand ops s fuel = some out := by
  rw [Execution,VM.execution_iff,runs_iff,spread_effect]
  exact pack_iff

theorem expanded_iff : (∃ n, Execution ops s n out) ↔ Spread.Expands ops s out := by
  rw [← Spread.expand_iff]
  exact ⟨fun ⟨n,ran⟩ => ⟨n,execution_iff.mp ran⟩,
    fun ⟨n,ran⟩ => ⟨n,execution_iff.mpr ran⟩⟩

theorem monotone {more : Nat} (ran : Execution ops s fuel out) (enough : fuel ≤ more) :
    Execution ops s more out :=
  execution_iff.mpr (Spread.expand_mono (execution_iff.mp ran) enough)

theorem unique {more other} (left : Execution ops s fuel out)
    (right : Execution ops s more other) : out = other :=
  (expanded_iff.mp ⟨_,left⟩).deterministic (expanded_iff.mp ⟨_,right⟩)

end JsProof.Flow.Iteration
