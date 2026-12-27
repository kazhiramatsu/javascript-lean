import Test262KeyedRecordInspect

/-!
One step for every source command. A thrown TypeError must originate
inside the invoked method after all argument evaluations. Verification
of the coercion counter reads the state returned by that very error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)

def run (s : State) : Cmd → Option State
  | .declare x e => do
    let (v,t) ← eval s e
    t.bind x v
  | .alias op => do
    locate s op
    s.bind op.method.label (.object (method op))
  | .cls shape => s.declareClass shape
  | .beginCount => s.bind "coercionCalls" (num 0)
  | .count n => do
    guard (decide (ObjectBox.lookup s.heap "coercionCalls" = some (.primitive (.number (.ofNat n)))))
    return s
  | .inspect op k => inspect s op k
  | .write x k v => write s x k v
  | .rejects c => rejects s c

def Bound (s : State) (x : String) (v : V) (z : State) :=
  ObjectBox.lookup s.heap x = none ∧ z = s.update (ObjectBox.put s.heap x v)

def Step (s z : State) : Cmd → Prop
  | .declare x e => ∃ v t, Evaluated s v t e ∧ Bound t x v z
  | .alias op => Located s op ∧ Bound s op.method.label (.object (method op)) z
  | .cls shape => s.declareClass shape = some z
  | .beginCount => Bound s "coercionCalls" (num 0) z
  | .count n => ObjectBox.lookup s.heap "coercionCalls" = some (.primitive (.number (.ofNat n))) ∧ z = s
  | .inspect op k => Inspected s op z k
  | .write x k v => Written s x k v z
  | .rejects c => Rejected s c z

variable {s z : State} {x : String} {v : V} {cmd : Cmd}

theorem bound_iff : s.bind x v = some z ↔ Bound s x v z := by
  constructor
  · intro ok
    obtain ⟨_,free,done⟩ := unpack ok
    cases done
    exact ⟨Option.isNone_iff_eq_none.mp (guarded free),rfl⟩
  · rintro ⟨free,rfl⟩
    exact repack (x := ()) (by rw [free];rfl) rfl

theorem step_iff : run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | declare _ _ =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,input,ok⟩ := unpack ok
      exact ⟨_,_,eval_iff.mp input,bound_iff.mp ok⟩
    · rintro ⟨_,_,input,bound⟩
      exact repack (eval_iff.mpr input) (bound_iff.mpr bound)
  | alias _ =>
    constructor
    · intro ok
      obtain ⟨_,found,ok⟩ := unpack ok
      exact ⟨locate_iff.mp found,bound_iff.mp ok⟩
    · rintro ⟨found,bound⟩
      exact repack (locate_iff.mpr found) (bound_iff.mpr bound)
  | cls _ => exact Iff.rfl
  | beginCount => exact bound_iff
  | count _ =>
    constructor
    · intro ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases done
      exact ⟨of_decide_eq_true (guarded eq),rfl⟩
    · rintro ⟨eq,rfl⟩
      exact repack (x := ()) (by rw [decide_eq_true eq];rfl) rfl
  | inspect _ _ => exact inspect_iff
  | write _ _ _ => exact write_iff
  | rejects _ => exact rejects_iff
end JsProof.Test262.KeyedRecord
