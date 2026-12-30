import Test262TemporalShiftEdgeInit

/-!
Compare argument evaluation order for inline records and for previously initialized constants. Reuse ordered ToTemporalDuration conversion, including the extra copy when the operand is the result of negated.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge (Receiver Local locate Located located)
open Objects.Temporal.ShiftEdge (Failed fails failed)
open TemporalDayEdge (Expr Evaluates evaluated point pointValid)
open TemporalLex (take Reader word string arrow)
open TemporalDefault (Amount)
open TemporalMonthOverflow (signed)
open TemporalTypes (negateDuration)
open GeneratorMeta (key ascii V)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Ready)
open TemporalShiftError (Env site)
open TemporalStringPrecision (Bound bound)
variable {S : Type} {w u t z m : World S} {e : Env} {r : Realm} {b b' : Binding}
  {i j k h n fn : ObjectId} {a : Args} {d : Duration} {strict sub : Bool}
  {x : Receiver} {p : Local} {src : Origin} {q : Program}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalMonthOverflow (Stored)
open TemporalTypes (Clean)
variable {l : Handles} {f : Family} {v : Input} {y : Payload} {ns : Int} {reject : Bool}
open TemporalDefault (Allocated Slot Material Converted)
open TemporalMonthOverflow (Defaults omitted)
open TemporalInvalid (MemberLookup Caught)
variable {amt : Amount}

def Order (strict : Bool) (e : Env) (sub : Bool) (w t : World S) (i j k : ObjectId) :
    Args → Prop
  | .bound name _ reject =>
      TemporalBuiltin.Resolved strict w.heap e.base.root e.duration (.ctor "Duration") ∧
      e.base.calls e.duration = true ∧ Bound strict name (.object j) ∧
      (reject = true → Bound strict "options" (.object k)) ∧ Lookup e sub t i
  | .inlineFields _ _ => Lookup e sub w i

structure Supplied (strict : Bool) (e : Env) (a : Args) (sub : Bool)
    (w : World S) (i j k : ObjectId) (t : World S) : Prop where
  order : Order strict e sub w t i j k a
  evaluated : ∃ u, Allocated e.base w (some a.amount) j u ∧
    OptionsCreated e.base u k a.rejects t
  duration : Slot e.base t j (some a.amount)
  option : HasPolicy e.base t k a.rejects
  ext : w.extendsHeap t

theorem supply (s : Bool) (home : Home e l w) (held : Held e.base w (point x p) i)
    (sub : Bool) (ok : TemporalDefault.present (some a.amount) = true) :
    ∃ j k t, Supplied s e a sub w i j k t := by
  obtain ⟨j,u,created,slot,wu⟩ := TemporalDefault.allocate e.base w ok
  obtain ⟨k,t,policy,stored,ut⟩ := options e.base u a.rejects
  have wt := World.append wu ut
  refine ⟨_,_,_,?_,⟨_,created,policy⟩,TemporalDefault.Slot.later slot ut,stored,wt⟩
  cases a with
  | inlineFields => exact lookup home held sub
  | bound =>
    exact ⟨home.live.dates.operand s,home.live.dates.callable.2,bound _ _ _,
      fun _ => bound _ _ _,lookup (home.keep wt) (held.more wt) sub⟩

inductive Operand (r : Realm) (w : World S) (j : ObjectId) (sub : Bool) (d : Duration) :
    World S → Prop where
  | value {amount : Amount} {t : World S} :
    Slot r w j (some amount) → Converted r w j sub amount d t → Operand r w j sub d t
  | negated {k : ObjectId} {u t : World S} :
    Stored r w j d → TemporalTypes.CreatedDuration r w d k u →
    TemporalDefault.Signed r u d sub t → Operand r w j sub d t

theorem argument (h : Home e l w) (slot : Slot e.base w j (some amt))
    (ok : Material sub amt d) : ∃ t, Operand e.base w j sub d t ∧ w.extendsHeap t := by
  obtain ⟨_,converted,ext⟩ := TemporalDefault.convert slot h.clean ok
  exact ⟨_,.value slot converted,ext⟩

theorem reversed (given : Stored r w j d) (valid : (signed sub d).valid = true) :
    ∃ t, Operand r w j sub d t ∧ w.extendsHeap t := by
  have neg : sub = true → (negateDuration d).valid = true := by
    intro yes; subst sub; exact valid
  obtain ⟨_,u,copy,wu⟩ := TemporalTypes.createDuration r w given.valid
  obtain ⟨_,result,ut⟩ := TemporalDefault.make_signed r u neg
  exact ⟨_,.negated given copy result,World.append wu ut⟩

theorem durationSlot {name : String} (slot : Slot r w j (some (Args.bound name v false).amount))
    (ok : Material sub (Args.bound name v false).amount d) : Stored r w j d := by
  change Material sub (.instanceOf v) d at ok
  cases ok with
  | instanceOf hit _ =>
    have valid := TemporalConstruct.valid hit
    have actual := TemporalDefault.Slot.value slot hit
    have same : v.family = .duration := valid.2.2.1.symm
    exact ⟨same ▸ actual.2,actual.1,valid.2.2.2⟩

end JsProof.Test262.TemporalShiftEdge
