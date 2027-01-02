import FlowKeyedEffectsObserve

/-!
Each exercise starts with a fresh receiver and its own protocol
objects. The script conjunction hides only the terminal local states.
The trace for a single exercise retains the exact history and table.
The fixed budget is 132, and declarative completeness uses any common
sufficient budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


def scriptPlan (fuel : Nat) (arg : Protocol) (xs : List Exercise) :=
  KeyedSchedule.schedule (exercise fuel arg) xs

theorem append :
    Trace (scriptPlan fuel arg (xs ++ ys)) () () () ↔
    Trace (scriptPlan fuel arg xs) () () () ∧ Trace (scriptPlan fuel arg ys) () () () :=
  KeyedSchedule.append.trans ⟨fun ⟨⟨⟩,rest⟩ => rest,fun rest => ⟨(),rest⟩⟩

theorem execute_eq (arg : Protocol) (xs : List Exercise) :
    Query.eval (scriptPlan 132 arg xs) = execute arg xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Query.eval ((exercise 132 arg x).bind fun _ => scriptPlan 132 arg rest) = _
    rw [Query.bind,original,execute,ih]

theorem script_sound (ok : Trace (scriptPlan fuel arg xs) () () ()) : Complete arg xs := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    change Trace ((exercise fuel arg x).bind fun _ => scriptPlan fuel arg rest) () () () at ok
    obtain ⟨⟨⟩,⟨⟩,first,more⟩ := KeyedSchedule.joined.mp ok
    exact .more (exercise_sound first) (ih more)

theorem script_complete (ok : Complete arg xs) :
    Enough fun n => Trace (scriptPlan n arg xs) () () () := by
  induction ok with
  | nil => exact Enough.pure (KeyedSchedule.finish.mpr ⟨rfl,rfl⟩)
  | @more x rest first _ ih =>
    apply ((exercise_complete first).combine ih).map
    intro n both
    change Trace ((exercise n arg x).bind fun _ => scriptPlan n arg rest) () () ()
    exact KeyedSchedule.joined.mpr ⟨(),(),both.1,both.2⟩

theorem script_iff : (∃ n, Trace (scriptPlan n arg xs) () () ()) ↔ Complete arg xs :=
  ⟨fun ⟨_,ran⟩ => script_sound ran,fun ok => (script_complete ok).once⟩

def FileAt (helpers : Bool) (fuel : Nat) (p : KeyedEffects.Program) : Prop :=
  p.helper = helpers ∧ Trace (scriptPlan fuel p.arg p.body) () () ()

def File (helpers : Bool) (p : KeyedEffects.Program) : Prop :=
  ∃ f, FileAt helpers f p

theorem file_iff : File helpers p ↔ Passed helpers p := by
  constructor
  · rintro ⟨_,eq,ran⟩;exact ⟨eq,script_sound ran⟩
  · rintro ⟨eq,ok⟩
    obtain ⟨n,ran⟩ := script_iff.mpr ok
    exact ⟨n,eq,ran⟩

theorem accept_iff : p.accept helpers = true ↔ FileAt helpers 132 p := by
  rw [Program.accept,Bool.and_eq_true_iff,decide_eq_true_eq,FileAt,Trace,Query.trace,execute_eq]
  apply and_congr_right;intro _
  cases execute p.arg p.body with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | some u => cases u;exact ⟨fun _ => rfl,fun _ => rfl⟩

def PassAt (helpers : Bool) (fuel : Nat) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedEffects.lexAll strict effective ts ∧
    KeyedEffects.parse ts = some p ∧ FileAt helpers fuel p

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith KeyedEffects.lexAll strict effective ts ∧
    KeyedEffects.parse ts = some p ∧ File helpers p

theorem pass_iff {src : String} : Pass helpers strict src ↔ KeyedEffects.Pass helpers strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem admitted {src : String} (ok : PassAt helpers fuel strict src) :
    Pass helpers strict src := by
  obtain ⟨ts,p,lex,read,ran⟩ := ok
  exact ⟨ts,p,lex,read,fuel,ran⟩

theorem passBothAt {src header body : String} {ts : KeyedEffects.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedEffects.lexAll body = .ok ts) (read : KeyedEffects.parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) :
    PassAt helpers 132 mode (script mode src) :=
  ⟨ts,p,lexedWith KeyedEffects.lexAll bind comment lex mode,read,accept_iff.mp checked⟩

theorem passBoth {src header body : String} {ts : KeyedEffects.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : KeyedEffects.lexAll body = .ok ts) (read : KeyedEffects.parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) :
    Pass helpers mode (script mode src) :=
  admitted (passBothAt bind comment lex read checked mode)

end JsProof.Test262.KeyedEffectsComposition
