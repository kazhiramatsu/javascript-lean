import FlowTemporalPairPattern

/-!
Replay lexical reads in helper argument order. A field-list
length mismatch or a missing binding cannot be accepted. The result
binding is initialized in the first group and assigned in the second.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair

def fieldReads (strict : Bool) (e : Env) : List Key → List V → Plan S
  | [],[] => skip
  | k::ks,value::vs => see strict e k value (fieldReads strict e ks vs)
  | [],_::_ | _::_,[] => abort

theorem fieldReads_iff :
    Pass (fieldReads strict e ks vs) w a t b ↔
      ks.map (e.read (.script strict)) = vs.map some ∧ t = w ∧ b = a := by
  induction ks generalizing vs with
  | nil =>
    cases vs with
    | nil => exact skip_iff.trans ⟨fun h => ⟨rfl,h⟩,And.right⟩
    | cons _ _ => exact abort_iff.trans ⟨False.elim,fun h => by cases h.1⟩
  | cons k ks ih =>
    cases vs with
    | nil => exact abort_iff.trans ⟨False.elim,fun h => by cases h.1⟩
    | cons v vs =>
      rw [fieldReads,see_iff,ih,List.map_cons,List.map_cons,List.cons.injEq,and_assoc]

def observations (strict ym : Bool) (e : Env) (x : Sample) (i : ObjectId) : Plan S :=
  see strict e (key "result") (.object i)
    (fieldReads strict e (Locals.patternKeys ym) (Locals.fields ym x))

theorem observations_iff :
    Pass (observations strict ym e x i) w a t b ↔ Locals.Reads strict ym e x i ∧ t = w ∧ b = a := by
  rw [observations,see_iff,fieldReads_iff,Locals.Reads,and_assoc]

def store (strict first ym : Bool) (e f : Env) (x : Sample) (i : ObjectId) : Plan S :=
  before (fun _ _ => Flow.Counter.Trace
    (Flow.Counter.edit fun env => Locals.write strict first env (key "result") (.object i)) e () f)
    (observations strict ym f x i)

theorem store_iff :
    Pass (store strict first ym e f x i) w a t b ↔
      Locals.write strict first e (key "result") (.object i) = some f ∧
      Locals.Reads strict ym f x i ∧ t = w ∧ b = a := by
  rw [store,before_iff,observations_iff,Flow.Counter.edit_iff]

end JsProof.Test262.TemporalPairComposition
