import Test262TemporalHalfPointRun

/-!
Bind initialized constants to fresh objects and reuse the same identities
through all subsequent trials. The checker can replay one statement at a time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
open TemporalShiftSeries (Host Api)
variable {S : Type}
inductive Instruction where
  | declare (name : String) (src : Source)
  | compare (left right : String) (x : Trial)
  deriving Repr, Lean.ToExpr

def Instruction.tests : Instruction → Bool
  | .compare .. => true
  | _ => false

structure Program where
  family : Family
  since : Bool
  steps : List Instruction
  deriving Repr, Lean.ToExpr

def advance (f : Family) (back : Bool) (env : Env Point) : Instruction → Option (Env Point)
  | .declare name src => do
    guard (get name env).isNone
    let p ← src.point
    guard (decide (src.family = f ∧ p.payload.family = f))
    return (name,p)::env
  | .compare l r x => do
    let a ← get l env
    let b ← get r env
    guard (decide (x.since = back ∧ a.payload.family = f ∧ b.payload.family = f ∧
      a.offset = 0 ∧ b.offset = 0))
    guard (x.check a b)
    return env

def verifies (f : Family) (back : Bool) (env : Env Point) : List Instruction → Bool
  | [] => true
  | s::tail => (advance f back env s).any fun e => verifies f back e tail

theorem stop (f : Family) (back : Bool) (env : Env Point) : verifies f back env [] = true := rfl

theorem next (f : Family) (back : Bool) (env : Env Point) (s : Instruction)
    (more : Env Point) (tail : List Instruction)
    (ok : advance f back env s = some more) (rest : verifies f back more tail = true) :
    verifies f back env (s::tail) = true := by
  rw [verifies,ok]; exact rest

inductive Runs (strict : Bool) (h : Host) (f : Family) (back : Bool) (fn g : ObjectId) :
    Env ObjectId → List Instruction → World S → World S → Prop where
  | nil : Runs strict h f back fn g loc [] w w
  | declare : src.family = f → TemporalSpanSeries.Path strict h w src →
      TemporalSpanSeries.Built src p → Created h.base w p i t →
      Runs strict h f back fn g ((name,i)::loc) tail t z →
      Runs strict h f back fn g loc (.declare name src::tail) w z
  | compare {l r : String} : TemporalPrecision.get l loc = some i → TemporalPrecision.get r loc = some j →
      x.since = back → a.payload.family = f → x.Runs strict h fn g a b i j w t →
      Runs strict h f back fn g loc tail t z →
      Runs strict h f back fn g loc (.compare l r x::tail) w z

variable {w : World S} {h : Host} {fn g : ObjectId} {f : Family}
variable {env : Env Point} {loc : Env ObjectId} {ls : List Instruction} {back : Bool}

theorem runs (strict : Bool) (dom : domain f = true) (home : Home h f fn g w)
    (bound : Bound h.base w env loc) (ok : verifies f back env ls = true) :
    ∃ z, Runs strict h f back fn g loc ls w z ∧ w.extendsHeap z := by
  induction ls generalizing w env loc with
  | nil => exact ⟨w,.nil,World.unchanged _⟩
  | cons inst tail ih =>
    rw [verifies] at ok
    cases step : advance f back env inst <;> rw [step] at ok
    · cases ok
    cases inst with
    | declare name src =>
      obtain ⟨_,_,e⟩ := unpack step
      obtain ⟨p,material,e⟩ := unpack e
      obtain ⟨_,eq,e⟩ := unpack e
      cases e
      have fam := (of_decide_eq_true (guarded eq)).1
      obtain ⟨data,valid⟩ := TemporalSpanSeries.built material
      have api : Api h src.family w := fam.symm ▸ home.source
      obtain ⟨id,t,created,held,wt⟩ := TemporalRound.create h.base w valid
      obtain ⟨z,ran,tz⟩ := ih (home.keep wt) (.cons held (bound.more wt)) ok
      exact ⟨_,.declare fam (TemporalSpanSeries.path api strict) data created ran,World.append wt tz⟩
    | compare l r x =>
      obtain ⟨a,left,e⟩ := unpack step
      obtain ⟨b,right,e⟩ := unpack e
      obtain ⟨_,same,e⟩ := unpack e
      obtain ⟨_,good,e⟩ := unpack e
      cases e
      obtain ⟨method,fa,fb,offset⟩ := of_decide_eq_true (guarded same)
      obtain ⟨i,found,one⟩ := bound.fetch left
      obtain ⟨j,seen,two⟩ := bound.fetch right
      have pair : TemporalDelta.Pair h.base w a b i j := ⟨one,two,fa.trans fb.symm,offset⟩
      obtain ⟨t,did,wt⟩ := trial strict (fa.symm ▸ dom) (fa.symm ▸ home) pair (guarded good)
      obtain ⟨z,ran,tz⟩ := ih (home.keep wt) (bound.more wt) ok
      exact ⟨_,.compare found seen method fa did ran,World.append wt tz⟩

end JsProof.Test262.TemporalHalfPoint
