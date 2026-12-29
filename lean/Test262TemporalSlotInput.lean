import Test262TemporalSlotCompute

/-!
One level of options may enclose a relative date. Distinguish
the getter-free data properties of those options from the calendar
slot of the object supplied by the helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type}

inductive Arg where
  | constructed (x : Input)
  | bag (f : Family) (fields : Fields)
  | relative (op : TemporalInvalid.Op) (fields : Fields)
  deriving Lean.ToExpr, Repr

def Arg.value : Arg → Option Payload
  | .constructed input => input.evaluate
  | .bag f b => b.convert f
  | .relative _ b => b.convert .date

def context (r : Realm) (k : ObjectId) (op : TemporalInvalid.Op) :=
  let o : Object := { prototype := some r.objectProto }
  let o := match op with
    | .round => o.put (key "smallestUnit") (.fresh (GeneratorMeta.str "months"))
    | .total => o.put (key "unit") (.fresh (GeneratorMeta.str "seconds"))
    | _ => o
  o.put (key "relativeTo") (.fresh (.object k))

inductive Bound (r : Realm) (w : World S) (i : ObjectId) : Arg → ObjectId → Payload → Prop where
  | constructed : TemporalConstruct.Input.Valid a x → Held r w ⟨x,0⟩ j → Bound r w i (.constructed a) j x
  | bag : Converted b f x → BagAt r w b i j → Bound r w i (.bag f b) j x
  | wrap : Converted b .date x → BagAt r w b i k →
      w.heap.node j = some (context r k op) → Bound r w i (.relative op b) j x

section
variable {r : Realm} {w u t z : World S} {g h i j : ObjectId}
  {s : Site} {tag x : Payload} {strict : Bool} {op : TemporalInvalid.Op}
theorem Bound.more {e} (p : Bound r w i e j x) (ext : w.extendsHeap t) :
    Bound r t i e j x := by
  cases p with
  | constructed a b => exact .constructed a (b.more ext)
  | bag c d => exact .bag c (d.preserved ext)
  | wrap c d n => exact .wrap c (d.preserved ext) (ext.2 _ _ n).1

end

def readKey (w : World S) (j : ObjectId) (name : String) (v : V) :=
  ∀ call, Get call w.heap j (key name) (.object j) 2 (.normal v,w.heap)

inductive Inspected (w : World S) (i g h : ObjectId) : Arg → ObjectId → Payload → Prop where
  | constructed : w.internal j = some x → Inspected w i g h (.constructed a) j x
  | bag : Fetched w b i j g h → Converted b f x → Inspected w i g h (.bag f b) j x
  | wrap : readKey w j "relativeTo" (.object k) →
      (op = .round → readKey w j "smallestUnit" (GeneratorMeta.str "months")) →
      (op = .total → readKey w j "unit" (GeneratorMeta.str "seconds")) →
      Fetched w b i k g h → Converted b .date x → Inspected w i g h (.relative op b) j x

variable {r : Realm} {w u t z : World S} {g h i j : ObjectId}
  {s : Site} {tag x : Payload} {strict : Bool} {op : TemporalInvalid.Op}

theorem inspect {e} (protectedSlot : Tagged r w tag i g h) (clean : TemporalTypes.Clean r w)
    (arg : Bound r w i e j x) : Inspected w i g h e j x := by
  cases arg with
  | constructed _ p => exact .constructed p.slot
  | bag c d => exact .bag (fetched protectedSlot clean d) c
  | wrap c d node =>
    refine .wrap ?_ ?_ ?_ (fetched protectedSlot clean d) c
    · exact fun _ => ⟨_,Search.own node (Object.own_put _ _ _),Objects.Read.data⟩
    · intro eq call
      subst_vars
      exact ⟨_,Search.own node rfl,Objects.Read.data⟩
    · intro eq call
      subst_vars
      exact ⟨_,Search.own node rfl,Objects.Read.data⟩

end JsProof.Test262.TemporalSlot
