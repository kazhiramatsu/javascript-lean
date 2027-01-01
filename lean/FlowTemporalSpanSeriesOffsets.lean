import FlowTemporalSpanSeriesRun

/-!
Carry offset information alongside the location environment. Only declarations
extend this environment. A text operand always obtains its offset from parsing
and ignores the right-hand annotation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

open TemporalPrecision (get)
variable {item : Instruction} {ls rs : List Instruction} {env : Env Point} {endLoc : Env ObjectId}

def transfer (env : Env Point) : Instruction → Env Point
  | .declare x src => match build src with
    | some p => (x,p)::env
    | none => env
  | .compare .. => env

def endEnv : Env Point → List Instruction → Env Point
  | env,[] => env
  | env,item::tail => endEnv (transfer env item) tail

def zone (env : Env Point) (x : String) := ((get x env).map Point.offset).getD 0

def rightZone (env : Env Point) : Operand → Int
  | .ref y => zone env y
  | .text _ => 0

def hint (env : Env Point) : Instruction → Hint
  | .declare .. => (0,0)
  | .compare x arg _ => (zone env x,rightZone env arg)

def annotate : Env Point → List Instruction → List Item
  | _,[] => []
  | env,item::tail => (item,hint env item)::annotate (transfer env item) tail

theorem erase_offsets : (annotate env ls).map Prod.fst = ls := by
  induction ls generalizing env with
  | nil => rfl
  | cons _ _ ih => rw [annotate,List.map_cons,ih]

theorem annotate_append : annotate env (ls ++ rs) =
    annotate env ls ++ annotate (endEnv env ls) rs := by
  induction ls generalizing env with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,annotate,annotate,List.cons_append,endEnv,ih]

def evaluate (strict : Bool) (ctx : Context) (m : Host) (fn : ObjectId)
    (loc : Env ObjectId) (env : Env Point) (ls : List Instruction) (w : World S) :=
  TemporalPlans.evaluate (compile strict ctx m fn loc (annotate env ls)) w

theorem computed :
    evaluate strict ctx m fn loc env ls w = some (dest,z) ↔
      Segment strict ctx m fn loc (annotate env ls) w dest z :=
  TemporalPlans.computed.symm

theorem chain : evaluate strict ctx m fn loc env (ls ++ rs) w = some (dest,z) ↔
    ∃ endLoc mid, evaluate strict ctx m fn loc env ls w = some (endLoc,mid) ∧
      evaluate strict ctx m fn endLoc (endEnv env ls) rs mid = some (dest,z) := by
  rw [computed,annotate_append,append]
  exact exists_congr fun _ => exists_congr fun _ => and_congr computed.symm computed.symm

theorem projected (eq : evaluate strict ctx m fn loc env ls w = some (dest,z)) :
    Runs strict ctx m fn loc ls w z ∧ w.extendsHeap z ∧
      z.heap.nodes.length = w.heap.nodes.length + count ls ∧ z.symbol = w.symbol := by
  have h := project (computed.mp eq)
  rw [erase_offsets] at h
  exact ⟨h,post h⟩

end JsProof.Test262.TemporalSpanSeriesComposition
