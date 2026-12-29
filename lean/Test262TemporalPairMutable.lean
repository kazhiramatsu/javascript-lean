import Test262TemporalPairTable

/-!
A mutable lexical cell is unreadable until initialized. Assigning to
that same cell requires an initialized, writable binding. The traces
below distinguish the two operations and record their order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


namespace Locals
open TemporalMatrix (Take Closes)
open TemporalBoundary.Dense (Yield Opened)

def patternKeys (ym : Bool) :=
  if ym then [key "years",key "months",key "descr"]
  else [key "years",key "months",key "weeks",key "days",key "descr"]

def extra := [key "oneISO",key "twoISO",key "resultWeeks",key "resultWeeksISO",
  key "resultDays",key "resultDaysISO"]

def keys (ym : Bool) :=
  (patternKeys ym ++ [key "result"]).map (fun k => (k,TopLevel.Kind.mutable)) ++
    (if ym then [] else extra.map fun k => (k,TopLevel.Kind.constant))

def reserve (e : Env) : List (Key × TopLevel.Kind) → Env
  | [] => e
  | (k,kind)::ks => reserve (e.push k kind.initial) ks

def start (ym : Bool) (target : Object) := reserve ⟨target,[]⟩ (keys ym)

inductive Opens (strict : Bool) : Env → List (Key × TopLevel.Kind) → Env → Prop where
  | done : Opens strict e [] e
  | next {kind : TopLevel.Kind} : e.declare (.script strict) k kind = some f →
      Opens strict f ks g → Opens strict e ((k,kind)::ks) g

def write (strict first : Bool) (e : Env) (k : Key) (v : V) :=
  if first then e.initialize k v else e.assign (.script strict) k v

def update (e : Env) (k : Key) (v : V) := e.push k ⟨some v,true⟩

def put (e : Env) : List Key → List V → Env
  | k::ks,v::vs => put (update e k v) ks vs
  | _,_ => e

inductive Writes (strict first : Bool) : Env → List Key → List V → Env → Prop where
  | done : Writes strict first e [] [] e
  | next : write strict first e k v = some f → Writes strict first f ks vs g →
      Writes strict first e (k::ks) (v::vs) g

inductive Steps (strict first : Bool) (r : Host) (i : ObjectId) :
    Nat → World S → Env → List Key → List V → World S → Env → Prop where
  | done : Steps strict first r i n w e [] [] w e
  | next : Yield r.prior i n w v t → write strict first e k v = some f →
      Steps strict first r i (n+1) t f ks vs u g →
      Steps strict first r i n w e (k::ks) (v::vs) u g

def Pattern (strict first : Bool) (r : Host) (i : ObjectId)
    (w : World S) (e : Env) (ks : List Key) (vs : List V) (t : World S) (g : Env) :=
  ∃ m, Opened r.prior w i m ∧ Steps strict first r i 0 m e ks vs t g ∧ Closes t w.heap.nodes.length

theorem interleave {strict first : Bool} {r : Host} {i n : Nat} {w t : World S} {e g : Env}
    {vs : List V} {ks : List Key} (steps : Take r i n vs w t) (writes : Writes strict first e ks vs g) :
    Steps strict first r i n w e ks vs t g := by
  induction steps generalizing e ks with
  | done => cases writes;exact .done
  | step move _ ih =>
    cases writes with
    | next h rest => exact .next move h (ih rest)

theorem pattern {strict first : Bool} {r : Host} {i : Nat} {w t : World S} {e g : Env}
    {vs : List V} {ks : List Key} (steps : TemporalMatrix.Pattern r i vs w t)
    (writes : Writes strict first e ks vs g) : Pattern strict first r i w e ks vs t g := by
  obtain ⟨m,opened,values,finish⟩ := steps
  exact ⟨m,opened,interleave values writes,finish⟩

end Locals

end JsProof.Test262.TemporalPair
